"""Trusted, local Lean 4.37 worker. Public entry point is run(config, request).

The default provider accepts a path to lean and a list of project library roots.
No Lake invocation, object creation or modification of a library is necessary.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

WORKER = Path(__file__).resolve().parents[1] / "lean" / "Research.lean"
DEFAULT_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
_NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
def _encode(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def _exec(args, **kwargs):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    output = p.stdout.decode("utf-8", errors="replace").strip()
    if p.returncode:
        raise RuntimeError("Lean worker failed. " + output[-3200:])
    return output


def _environment(cfg):
    if any(cfg.get(k) for k in ("frozen_parts", "live_root", "manifest_pin")):
        raise ValueError("This worker requires a standalone Lean executable and explicit library paths")
    if not cfg.get("lean"):
        raise ValueError("Specify the path to a trusted Lean 4.37 executable in the lean configuration field")
    project = cfg.get("lib", [])
    if isinstance(project, (str, Path)):
        project = [project]
    project = [Path(p).resolve(strict=True) for p in project]
    if not all(p.is_dir() and os.pathsep not in str(p) for p in project):
        raise ValueError("Expected project library directories")
    # Reject drift in operator-pinned project builds before loading any new code.
    if cfg.get("local_pins"):
        for name,expected in cfg["local_pins"].items():
            if not _NAME.fullmatch(name) or not project:
                raise ValueError("Invalid local module pin")
            file = project[0].joinpath(*name.split(".")).with_suffix(".olean")
            if not file.is_file() or _sha(file) != expected.lower():
                raise ValueError(f"Recheck trusted project build and refresh profile for {name}")
    lean = Path(cfg["lean"]).resolve(strict=True)
    version = _exec([str(lean), "--version"], timeout=30)
    if not version.startswith("Lean (version 4.37.0,"):
        raise ValueError("This worker requires Lean 4.37.0")
    pin = _sha(lean)
    paths = [str(p) for p in project]
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    env.pop("LEAN_PATH", None)
    if paths:
        env["LEAN_PATH"] = os.pathsep.join(paths)
    return lean, env, version, pin, project


def _objects(libs, modules, *, strict=True):
    """Content-bind the explicit project artifacts represented in the import DAG."""
    inventory = {}
    extensions = {"olean", "olean.private", "olean.server", "ir"}
    if strict:
        extensions.add("ir.sig")
        folded = {m.casefold() for m in modules}
    for root in libs:
        for folder, dirs, files in os.walk(root, onerror=_raise):
            if strict and any((Path(folder) / d).is_symlink() for d in dirs):
                raise ValueError("Untracked project library link")
            rel = Path(folder).relative_to(root).parts
            for file in files:
                stem, _, ext = file.partition(".")
                if ext.casefold() not in extensions:
                    continue
                name = ".".join((*rel, stem))
                if strict and name.casefold() in folded and (name not in modules or ext not in extensions):
                    raise ValueError("Ambiguous project module spelling")
                if name in modules and ext in extensions:
                    path = Path(folder) / file
                    if strict and path.is_symlink():
                        raise ValueError("Untracked project artifact link")
                    inventory[str(path)] = _sha(path)
    return inventory


def _raise(e):
    raise e


def _validate(cfg, request):
    imports = cfg.get("imports", [])
    if not isinstance(imports, list) or not all(isinstance(m, str) and _NAME.fullmatch(m)
                                                for m in imports):
        raise ValueError("imports must be ordinary dotted Lean module names")
    batch = request.get("action") == "batch"
    raw = request.get("items") if batch else [request]
    if not isinstance(raw, list) or not raw:
        raise ValueError("Expected one or more extract or resolve requests")
    items = []
    for r in raw:
        action = r["action"]
        names = r.get("names", [])
        if not isinstance(names, list) or not all(isinstance(n, str) and n for n in names):
            raise ValueError("names must be a list of declaration names")
        if action not in ("extract", "resolve") or (not names and (action == "resolve" or not imports)):
            raise ValueError("Specify a supported action and a nonempty candidate list or extraction imports")
        target = r.get("target", "") if action == "resolve" else ""
        if not isinstance(target, str) or (action == "resolve" and not target.strip()):
            raise ValueError("A target proposition or @declaration is required")
        decl = target[1:] if target.startswith("@") and _NAME.fullmatch(target[1:]) else ""
        if target and not decl and not cfg.get("allow_terms", True):
            raise ValueError("This interface permits @declaration targets only")
        suppliers, decide = r.get("suppliers", []), r.get("decide", False)
        if not isinstance(suppliers, list) or len(suppliers) > 100 or not all(
                isinstance(s, str) and _NAME.fullmatch(s) for s in suppliers):
            raise ValueError("suppliers must contain at most 100 dotted declaration names")
        if type(decide) is not bool:
            raise ValueError("decide must be a boolean")
        if action != "resolve" and (suppliers or decide):
            raise ValueError("Only resolve accepts suppliers or decide")
        rounds = r.get("rounds", 1)
        if type(rounds) is not int or not 1 <= rounds <= 4:
            raise ValueError("rounds must be an integer from 1 through 4")
        items.append(dict(action=action, names=names, target=target, targetDecl=decl,
                          suppliers=suppliers, decide=decide, rounds=rounds))
    return batch, {"imports": imports, "items": items}


def _peak_mib(proc):
    """Read the Windows worker's high-water mark while it is alive."""
    if sys.platform != "win32" or not hasattr(proc, "_handle"):
        return 0
    import ctypes as c
    from ctypes import wintypes as w

    class Counters(c.Structure):
        _fields_ = [("cb", w.DWORD), ("faults", w.DWORD)] + [
            ("size" + str(n), c.c_size_t) for n in range(8)]

    stats = Counters()
    stats.cb = c.sizeof(stats)
    if c.windll.psapi.GetProcessMemoryInfo(w.HANDLE(int(proc._handle)), c.byref(stats), stats.cb):
        return stats.size0 / 1048576
    return 0


def _invoke(lean, folder, env, timeout):
    args = [str(lean), "-j1", "-M4600", "--tstack=65536", "Research.lean"]
    flags = getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0)
    log = folder / "output.log"
    start = time.perf_counter()
    peak = 0
    with log.open("wb") as f:
        with subprocess.Popen(args, cwd=folder, env=env, stdout=f,
                              stderr=subprocess.STDOUT, creationflags=flags) as proc:
            try:
                while proc.poll() is None:
                    peak = max(peak, _peak_mib(proc))
                    if time.perf_counter() - start > timeout:
                        raise TimeoutError("Lean worker exceeded its time limit")
                    try:
                        proc.wait(timeout=0.1)
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if proc.poll() is None:
                    proc.kill()
    if proc.returncode:
        raise RuntimeError("Lean worker failed. " + log.read_text("utf-8", errors="replace")[-2900:])
    stats = {"worker_s": round(time.perf_counter() - start, 4),
             "worker_peak_mib": round(peak, 2) if peak else None}
    (folder / "worker.json").write_bytes(_encode(stats))


def _read_cache(path, key, project, fields):
    if not path or not path.exists():
        return
    try:
        record = json.loads(path.read_bytes())
        evidence = record["evidence"]
        if record["checksum"] != _digest(_encode(evidence)) or evidence["key"] != key:
            return
        modules = set(evidence["modules"])
        recorded = evidence["objects"]
        worker, job, _, version, pin, _, _ = fields
        if (evidence["worker_sha256"] != worker or evidence["job"] != job
                or evidence["toolchain"] != version or evidence["package_pin"] != pin
                or evidence["imports"] != job["imports"] or not set(job["imports"]) <= modules
                or len(evidence["results"]) != len(job["items"])):
            return
        if _objects(project, modules) == recorded:
            return evidence
    except (ValueError, KeyError, TypeError, OSError, AttributeError):
        return


def run(config: dict, request: dict) -> dict:
    """Extract imported declarations or try a finite candidate list against a goal.

    A kernel_checked row certifies the generated expression relative to the
    loaded environment. Inspect allowed and axioms separately. Loading an
    existing constant is not independent kernel replay of its dependencies.
    """
    t0 = time.perf_counter()
    batch, job = _validate(config, request)
    lean, env, version, pin, project = _environment(config)
    imports = job["imports"]
    src = WORKER.read_text(encoding="utf-8").replace(
        "-- ENGINE_IMPORTS", "\n".join(f"import {m}" for m in imports))
    # A full imported project can exceed the small worker's default walk.
    # Only specialize the constant for named proofs. The changed Lean source
    # participates in the cache key. A cut-off still gives an unknown result.
    if any(item.get("target", "").startswith("@") for item in job["items"]):
        budget = int(config.get("trace_budget", 30000))
        if not 1 <= budget <= 400000:
            raise ValueError("Bad named-target trace limit")
        src = src.replace("seen.size > 30000 then", f"seen.size > {budget} then")
    fields = [_digest(src.encode()), job, str(lean), version, pin, env.get("LEAN_PATH", ""), 1]
    key = _digest(_encode(fields))
    cache = Path(config["cache"]).resolve() if config.get("cache") else None
    receipt = cache / (key + ".json") if cache else None
    if cache:
        cache.mkdir(parents=True, exist_ok=True)

    evidence = _read_cache(receipt, key, project, fields=fields)
    cached = evidence is not None
    if evidence is None:
        with tempfile.TemporaryDirectory(dir=cache, prefix="lean-") as tmp:
            folder = Path(tmp)
            (folder / "Research.lean").write_bytes(src.encode())
            (folder / "request.json").write_bytes(_encode(job))
            _invoke(lean, folder, env, int(config.get("timeout", 150)))
            data = json.loads((folder / "response.json").read_bytes())
            if len(data["results"]) != len(job["items"]):
                raise RuntimeError("Incomplete Lean response")
            stats = folder / "worker.json"
            evidence = dict(key=key, modules=data["modules"], results=data["results"],
                            measurements=json.loads(stats.read_bytes()) if stats.exists() else {},
                            objects=_objects(project, set(data["modules"])),
                            toolchain=version, package_pin=pin, imports=imports,
                            job=job, worker_sha256=_digest(src.encode()))
            if receipt:
                encoded = _encode(dict(evidence=evidence, checksum=_digest(_encode(evidence))))
                tmpfile = folder / "receipt.json"
                tmpfile.write_bytes(encoded)
                os.replace(tmpfile, receipt)
    fingerprint = _digest(_encode([evidence["key"], evidence["objects"]]))
    allowed = set(config.get("allow_axioms", DEFAULT_AXIOMS))
    results = evidence["results"]
    for result in results:
        for row in result["rows"]:
            row["allowed"] = (row["status"] in {"loaded", "kernel_checked"}
                              and set(row["axioms"]) <= allowed
                              and "sorryAx" not in row["axioms"])
            if "reduced" in row:
                reduced = row["reduced"]
                reduced["allowed"] = (reduced["status"] == "kernel_checked"
                    and set(reduced["axioms"]) <= allowed and "sorryAx" not in reduced["axioms"]
                    and not reduced["uses_target_directly"]
                    and (not result.get("target", "").startswith("@") or reduced["uses_target"] is False))
    response = {"results": results} if batch else results[0]
    return {**response, **evidence.get("measurements", {}),
            "toolchain": version, "imports": imports, "fingerprint": fingerprint,
            "cached": cached, "elapsed_s": round(time.perf_counter() - t0, 4),
            "receipt": str(receipt) if receipt else None}
