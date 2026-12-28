"""Cross-project discovery from exact exported references. Never merge environments."""
import json
from . import bulk, name_index
from .store import digest

# Start with the sparse reference postings, then check the actual dependency
# array. Older non-bulk environments use the small unindexed path.
VISIBLE = """ CROSS JOIN file f INDEXED BY filebody CROSS JOIN snapshot s
    WHERE f.body=d.body AND f.snap=s.id AND s.origin='environment' AND d.status='loaded' """
SMALL = """ FROM snapshot s CROSS JOIN file f CROSS JOIN decl d INDEXED BY bybody
    WHERE s.origin='environment' AND coalesce(json_extract(s.meta,'$.bulk'),0)=0
          AND f.snap=s.id AND d.body=f.body AND d.status='loaded' """
FIELDS = """SELECT d.id,d.name,d.kind,s.label,s.rev AS revision,s.toolchain,
                   f.marker AS module,f.path,d.line,d.body"""
DEPENDENCY = """ AND EXISTS(SELECT 1 FROM json_each(d.extra,'$.dependencies') WHERE value=:name)"""
ORDER = """ ORDER BY label,module,name,id LIMIT :limit OFFSET :offset"""


def _page(db, sql, args):
    rows = db.execute("WITH matches AS ("+sql+") SELECT *,count(*) OVER () AS total FROM matches"+ORDER,args)
    items = []
    total = None
    for row in rows:
        result = dict(row)
        total = result.pop("total")
        body = result.pop("body")
        if "types" in result:
            types = json.loads(result.pop("types") or "null")
            result["edge"] = ("unknown" if not isinstance(types,list) else
                              "type" if args["name"] in types else "value_only")
        if "statement" in result:
            result["statement_sha256"] = digest(result.pop("statement").encode())
        if args["indexed"]:
            pin = db.execute("""SELECT f.grp FROM name_file f JOIN name_publication p ON p.id=f.pub
                WHERE p.label=? AND p.revision=? AND f.module=? AND f.path=? AND f.body=?""",
                (result["label"],result["revision"],result["module"],result["path"],body)).fetchone()
            if pin:
                result["group"] = pin[0]
                result["ref"] = name_index._ref(result)
        items.append(result)
    if total is None:
        total = db.execute("SELECT count(*) FROM ("+sql+")",args).fetchone()[0] if args["offset"] else 0
    return dict(total=total,items=items,limit=args["limit"],offset=args["offset"])


def explore(db, name, limit, offset, selected=None):
    tables = {r[0] for r in db.execute("SELECT name FROM sqlite_schema WHERE name IN ('bulk_refs','name_file')")}
    args = dict(name=name,limit=limit,offset=offset,token="deps : "+bulk.ref(name),
                indexed="name_file" in tables)
    columns = FIELDS + """,json_extract(d.extra,'$.type_dependencies') AS types """
    callers = columns + SMALL + DEPENDENCY
    if "bulk_refs" in tables:
        callers += " UNION ALL "+columns+" FROM bulk_refs b CROSS JOIN decl d "+VISIBLE+"""
            AND bulk_refs MATCH :token AND d.id=b.rowid AND json_extract(s.meta,'$.bulk')=1""" + DEPENDENCY
    result = dict(callers=_page(db,callers,args), bulk_postings="bulk_refs" in tables,
        note="Direct users of this exact spelling in current exports. Type matches use indexed shapes. "
             "They are discovery leads. Compare the exact statements, pins and full audits separately. "
             "Imported-only, historical and unindexed consumers can be absent.")
    if selected:
        args["shape"] = selected["type_shape"]
        shapes = "SELECT :shape WHERE :shape IS NOT NULL"
    else:
        shapes = "SELECT DISTINCT d.shape FROM decl d INDEXED BY byname"+VISIBLE+" AND d.name=:name AND d.shape IS NOT NULL"
    peers = FIELDS + ",d.shape AS type_shape,d.statement FROM decl d INDEXED BY byshape"+VISIBLE+"""
         AND d.shape IS NOT NULL AND d.shape IN (""" + shapes + """) AND d.name<>:name"""
    result["other_names"] = _page(db,peers,args)
    return result
