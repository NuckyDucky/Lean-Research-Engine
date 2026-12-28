"""CLI/MCP input conveniences. No graph traversal or evidence selection by rank."""
import json
import re


class _Pinned(int):
    """Carry a selected origin through audit, history and compare's internal get calls."""

    def __new__(cls, ident, label):
        value = int.__new__(cls, ident)
        value.label = label
        return value


def _resolve(engine, ref, label, key):
    if label is not None and not label.strip():
        raise ValueError("Snapshot label must be nonempty")
    if isinstance(ref, str):
        ref = ref.strip()
        if not ref or len(ref) > 12000:
            raise ValueError("Expected an ID or declaration name")
        if ref.startswith(("leanref-", "chosen:", "dated:")):
            from .names import pin
            return _Pinned(*pin(engine.db, ref, label))
        if re.fullmatch(r"[+-]?[0-9]+", ref):
            ref = int(ref)
    if isinstance(ref, int):
        if not 0 < ref < 2**63:
            raise ValueError("Expected a positive 64-bit declaration ID")
        return _Pinned(ref, label) if label else ref

    condition = "d.name=?"
    args = [ref]
    if "." not in ref:
        condition += " OR (d.short=? AND d.name<>d.short)"
        args.append(ref)
    where = " AND s.label=?" if label else ""
    if label:
        args.append(label)
    # Start with the name indexes. Starting from the snapshot for an OR
    # across name and short would visit every declaration of that release.
    rows = engine.db.execute(f"""SELECT DISTINCT d.id,d.name,s.label
        FROM decl d CROSS JOIN file f ON f.body=d.body CROSS JOIN snapshot s ON s.id=f.snap
        WHERE ({condition}){where} LIMIT 7""", args).fetchall()
    if not rows:
        location = f" in snapshot {label!r}" if label else ""
        raise ValueError(f"No active declaration named {ref!r}{location}. Use search to check names and stats for labels.")
    if len(rows)>1:
        options = ", ".join(f"{name} (ID {i}, {snap})" for i,name,snap in rows[:6])
        flag = "--right-label (right_label)" if key=="right" else "--label (label)"
        hint = "Use a fully qualified name or a numeric ID" if label else f"Use {flag} or a numeric ID"
        raise ValueError(f"Ambiguous {key} {ref!r}. {hint}. Use history with appendix=true to compare dated entries. Matches include {options}")
    ident, _, snap = rows[0]
    return _Pinned(ident, snap)


def bind_refs(engine, command, params):
    args = dict(params)
    keys = ("left","right") if command=="compare" else ("ident",)
    if command=="compare" and "label" in args and "right_label" not in args:
        # Pin two names together. A numeric right reference retains its own
        # identity, including when passed as a CLI string.
        ref=args["right"]
        if isinstance(ref,str) and not re.fullmatch(r"[+-]?[0-9]+",ref.strip()):
            args["right_label"]=args["label"]
    for key in keys:
        label = args.pop("right_label" if key=="right" else "label", None)
        args[key] = _resolve(engine,args[key],label,key)
    return args


_ARITY = {"const":3,"app":3,"lam":4,"forall":4,"let":4,"proj":4,"sort":2,
          "bvar":2,"fvar":2,"mvar":2,"nat":2,"str":2,"succ":2,"param":2,
          "level_mvar":2,"max":3,"imax":3}
_HINT = 'Use a bare Lean symbol or a JSON tree such as ["const","Nat","_"] or ["app","?f","_"].'


def _wild(x):
    return isinstance(x,str) and (x=="_" or x.startswith("?"))


def tree_pattern(raw):
    if isinstance(raw,str):
        raw = raw.strip()
        if raw.startswith(("[",'"',"{")):
            try:
                raw=json.loads(raw)
            except json.JSONDecodeError as exc:
                raise ValueError("Invalid tree JSON. "+_HINT) from exc
        if isinstance(raw,str):
            if not raw.strip() or re.search(r"\s",re.sub("«[^»]*»","",raw)):
                raise ValueError(_HINT)
            return ["const",raw,"_"]
    if not isinstance(raw,list) or not raw:
        raise ValueError(_HINT)
    # Copy the container paths, so that nested c aliases never mutate MCP requests.
    result=list(raw)
    stack=[result]
    while stack:
        n=stack.pop()
        if not n or not isinstance(n[0],str):
            raise ValueError("Missing expression tag. "+_HINT)
        if n[0]=="c":
            n[0]="const"
        tag=n[0]
        if _wild(tag):
            continue
        if tag not in _ARITY or len(n)!=_ARITY[tag]:
            raise ValueError(f"Invalid expression tag or arity for {tag!r}. "+_HINT)
        if tag=="const":
            if not isinstance(n[1],str) or not n[1] or not (isinstance(n[2],list) or _wild(n[2])):
                raise ValueError("A const needs a name and a level array or wildcard. "+_HINT)
        arity={"app":2,"forall":2,"lam":2,"let":3,"proj":1}.get(tag,0)
        for i in range(-arity,0):
            if _wild(n[i]):
                continue
            if not isinstance(n[i],list):
                raise ValueError(f"Expected a nested expression in {tag}. "+_HINT)
            n[i]=list(n[i])
            stack.append(n[i])
    return result
