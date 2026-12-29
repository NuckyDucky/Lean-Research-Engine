"""Replay source-pinned Lean proofs on a fresh GitHub runner. No data directory required."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
LEAN = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
MATHLIB = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
OK = {"propext", "Quot.sound", "Classical.choice"}
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)")
REPORT = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, info):
    if not ok:
        raise ValueError(info)


def plan(batch, upstream):
    records = json.loads((ROOT / "sources.json").read_bytes())[batch]
    sources, deps, mathlib = {}, {}, set()
    for name, spec in records.items():
        check(re.fullmatch(r"\w+(?:\.\w+)*", name), name)
        base = upstream if spec["upstream"] else ROOT
        path = base / (name.replace(".", "/") + ".lean")
        check(path.is_file() and sha(path) == spec["sha256"], f"source mismatch {name}")
        text = path.read_text("utf-8-sig")
        count = len(re.findall(r"(?m)^\s*#print\s+axioms\s+", text))
        check(count == spec["queries"], f"unexpected report count for {name}")
        sources[name] = (base, path)
        imps = set(IMPORT.findall(text))
        mathlib.update(i for i in imps if i.split(".")[0] == "Mathlib")
        deps[name] = sorted(i for i in imps if i.split(".")[0] not in
                            {"Mathlib", "Lean", "Std", "Init", "Batteries", "Qq", "Aesop"})
        missing = set(deps[name]) - set(records)
        check(not missing, f"unlisted imports of {name} {sorted(missing)}")
    order = []
    while len(order) < len(records):
        ready = [n for n in records if n not in order and set(deps[n]) <= set(order)]
        check(ready, "cyclic private module imports")
        order.extend(ready)
    return records, sources, deps, order, sorted(mathlib)


def compile_batch(args, data):
    specs, sources, deps, order, mathlib = data
    out = args.out.resolve()
    logs = out / "reports"
    lib = out / "lib"
    logs.mkdir(parents=True, exist_ok=False)
    lib.mkdir()
    manifest = ROOT / "lake-manifest.json"
    original = sha(manifest)
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    print(version, flush=True)
    check(LEAN in version and "version 4.37.0," in version, "wrong compiler")
    pkgs = json.loads(manifest.read_bytes())["packages"]
    pins = {p["name"]: p["rev"] for p in pkgs}
    check(pins["mathlib"] == MATHLIB and len(pins) == 9, "wrong mathlib manifest")
    t = time.monotonic()
    subprocess.run(["lake", "exe", "cache", "get", *mathlib], check=True, cwd=ROOT)
    check(sha(manifest) == original, "the locked manifest changed")
    paths = [lib]
    for name, pin in pins.items():
        package = ROOT / ".lake" / "packages" / name
        actual = subprocess.check_output(["git","rev-parse","HEAD"], cwd=package, text=True)
        check(actual.strip() == pin, f"package revision mismatch {name}")
        paths.append(package / ".lake" / "build" / "lib" / "lean")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    t0 = time.monotonic()
    report = dict(commit=os.getenv("GITHUB_SHA"), attempt=os.getenv("GITHUB_RUN_ATTEMPT"),
                  batch=args.batch, compiler=version, pins=pins, manifest=original,
                  prepare_seconds=round(t0-t, 3), modules={})
    rows = report["modules"]
    for name in order:
        base, src = sources[name]
        row = {**specs[name], "deps": deps[name]}
        rows[name] = row
        blocked = [n for n in deps[name] if rows[n]["state"] != "passed"]
        if blocked:
            print("BLOCKED", name, blocked, flush=True)
            row.update(state="blocked", blocked_by=blocked)
            continue
        check(sha(src) == row["sha256"], f"changed source {name}")
        obj = lib / (name.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean","-j2","-M7200","--tstack=65536","-o",str(obj),str(src.relative_to(base))]
        print("CHECK", name, flush=True)
        tick = time.monotonic()
        proc = subprocess.run(cmd, cwd=base, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, errors="replace")
        log = logs / (name + ".log")
        log.write_text(proc.stdout, encoding="utf-8")
        queries = REPORT.findall(proc.stdout)
        extra = sorted({a.strip() for _,raw in queries for a in raw.split(",") if a.strip()} - OK)
        passed = (proc.returncode == 0 and obj.is_file() and not extra and
                  len(queries) == row["queries"] and "declaration uses 'sorry'" not in proc.stdout)
        row.update(state="passed" if passed else "failed", reports=len(queries),
                   seconds=round(time.monotonic()-tick, 3), exit_code=proc.returncode,
                   extra_axioms=extra, log_sha256=sha(log), declarations=[q for q,_ in queries])
        if passed:
            row["object_sha256"] = sha(obj)
        else:
            print(proc.stdout[:12000])
        print(row["state"],name,row["reports"],"/",row["queries"],row["seconds"],"s",
              "extra",extra,flush=True)
        (logs/"report.json").write_text(json.dumps(report, indent=2)+"\n")
    report["compile_seconds"] = round(time.monotonic()-t0, 3)
    report["passed"] = sum(row["state"]=="passed" for row in rows.values())
    (logs/"report.json").write_text(json.dumps(report, indent=2)+"\n")
    print(report["passed"], "of",len(order), "passed",report["compile_seconds"],"s")
    return int(report["passed"] != len(order))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("batch")
    parser.add_argument("--upstream", type=Path, default=ROOT/"upstream")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    data = plan(args.batch, args.upstream.resolve())
    print("Plan", args.batch, len(data[0]), "sources,", sum(s["queries"] for s in data[0].values()),
          "reports,",len(data[-1]),"mathlib roots",flush=True)
    if not args.plan:
        check(args.out is not None, "--out is required")
        sys.exit(compile_batch(args, data))
