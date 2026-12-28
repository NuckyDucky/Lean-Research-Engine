"""Read-only discovery of active shared modules. Feedback never confers evidence.

Only an active, matching publication supplies callable references. Local edges
are for discovery within one import group, not a transitive proof audit.
"""
import json
from pathlib import Path
import re
import sqlite3
import time

from . import feedback, link_index, name_index
from .name_log import _transaction
from .sharing import MAX_BYTES
from .store import digest

CODE_PAGE = 16 * 1024
LINK_LIMIT = 4
_FIELDS = """i.id,i.project,i.author,i.title,i.paper,i.module,i.source_sha256,i.ref,
             i.created,i.expires,i.accepted,i.evidence,i.label,i.revision,i.source_revision,
             i.receipt_sha256,i.object_sha256,i.basis,i.source_path"""
_ACTIVE = "i.withdrawn IS NULL AND i.pruned IS NULL AND (i.accepted IS NOT NULL OR i.expires>:now)"
# Literal substring searches. A declaration can match more than once in a
# module and the same name may be present in many different publications.
_MATCH = """WITH hits AS (
    SELECT i.id, min(CASE
        WHEN :q='' OR i.id=:q OR i.ref=:q THEN 0
        WHEN d.name=:q THEN 1
        WHEN i.title=:q OR i.module=:q THEN 2
        WHEN d.statement=:q THEN 3
        WHEN instr(lower(d.name),lower(:q)) THEN 4
        WHEN instr(lower(i.title),lower(:q)) OR instr(lower(i.module),lower(:q)) THEN 5
        WHEN instr(i.ref,:q) OR instr(i.id,:q) THEN 6
        WHEN instr(lower(d.statement),lower(:q)) THEN 7
        WHEN instr(lower(i.author),lower(:q)) OR instr(lower(i.paper),lower(:q)) THEN 8
        ELSE 9 END) AS priority, count(d.name) AS declaration_count
    FROM main.shared_item i LEFT JOIN main.shared_decl d ON d.item=i.id
    WHERE """+_ACTIVE+""" AND (:project IS NULL OR i.project=:project)
    GROUP BY i.id HAVING priority < 9)"""


def _page(limit, offset):
    if type(limit) is not int or not 1 <= limit <= 100 or type(offset) is not int or not 0 <= offset < 2**63:
        raise ValueError('Expected limit 1..100 and nonnegative offset')


def _installed(db, table):
    return db.execute("SELECT 1 FROM main.sqlite_schema WHERE type='table' AND name=?", (table,)).fetchone()


def _rows(db, sql, params):
    cursor = db.cursor()
    cursor.row_factory = sqlite3.Row
    return cursor.execute(sql, params)


def _actions(ref, label):
    return dict(get=dict(ident=ref, label=label, compact=True),
                audit=dict(ident=ref, label=label, scope='full'))


def _describe(db, row):
    item = dict(row)
    item['feedback'] = feedback.summary(db, item['id'])
    item['state'] = 'preview'
    if not item['ref']:
        return item, None
    item['state'] = 'unresolved'
    try:
        pin = name_index.resolve(db, item['ref'])
    except ValueError:
        return item, None
    if (item['evidence'] != 'loaded' or
            any(item[k] != pin[k] for k in ('label', 'revision', 'module')) or
            (item['source_path'] is not None and Path(item['source_path']) != Path(pin['path'])) or
            not db.execute("""SELECT 1 FROM main.shared_decl
                         WHERE item=? AND decl=? AND name=? AND kind=?""",
                         (item['id'], pin['id'], pin['name'], pin['kind'])).fetchone()):
        return item, None
    item['pin'] = {k: pin[k] for k in ('ref', 'id', 'name', 'label', 'revision', 'module',
                                       'group', 'toolchain', 'active', 'type_shape')}
    if not pin['active']:
        item['state'] = 'historical'
        return item, None
    sid, meta = db.execute("SELECT id,meta FROM snapshot WHERE label=? AND rev=?",
                           (pin['label'], pin['revision'])).fetchone()
    groups = (json.loads(meta or '{}').get('pins') or {}).get('import_groups') or {}
    membership = [g for g, members in groups.items() if pin['module'] in members]
    if membership != ([pin['group']] if pin['group'] is not None else []) or (groups and not membership):
        return item, None
    item.update(state='current', **_actions(pin['ref'], pin['label']))
    status = link_index.status(db, sid, pin['revision'])
    if not status or status.get('label') != pin['label'] or not _installed(db, 'proof_links'):
        return item, None
    group = pin['group'] or ''
    root = db.execute('SELECT grp FROM proof_links WHERE snap=? AND decl=?',
                      (sid, pin['id'])).fetchone()
    if not root or root[0] != group:
        return item, None
    count, incoming, outgoing = db.execute("""
        SELECT count(*),coalesce(sum(p.incoming),0),coalesce(sum(p.outgoing),0)
        FROM main.shared_decl x JOIN decl d ON d.id=x.decl AND d.name=x.name AND d.kind=x.kind
        JOIN file f ON f.body=d.body AND f.snap=? AND f.marker=?
        JOIN proof_links p ON p.decl=d.id AND p.snap=f.snap AND p.grp=?
        WHERE x.item=? AND d.status='loaded'""", (sid, pin['module'], group, item['id'])).fetchone()
    item['proof_shape'] = dict(scope='local', group=pin['group'], linked_declarations=count,
                               incoming=incoming, outgoing=outgoing)
    return item, sid


def _local(db, sid, pin, ident):
    """Recheck every returned endpoint against the active file and pinned locator."""
    row = _rows(db, """
        SELECT d.id,d.name,d.kind,p.label,p.revision,p.toolchain,n.module,n.grp AS "group",
               l.incoming,l.outgoing,coalesce(substr(l.suppliers,1,?),x'') AS suppliers,
               coalesce(substr(l.users,1,?),x'') AS users
        FROM decl d JOIN file f ON f.body=d.body AND f.snap=?
        JOIN name_publication p ON p.label=? AND p.revision=?
        JOIN name_file n ON n.pub=p.id AND n.module=f.marker AND n.body=f.body AND n.path=f.path
        JOIN proof_links l ON l.snap=f.snap AND l.decl=d.id AND l.grp=coalesce(n.grp,'')
        WHERE d.id=? AND d.status='loaded' AND n.grp IS ?
          AND length(l.suppliers)=8*l.outgoing AND length(l.users)=8*l.incoming""",
        (8*LINK_LIMIT, 8*LINK_LIMIT, sid, pin['label'], pin['revision'], ident, pin['group'])).fetchone()
    if row:
        return dict(row, ref=name_index._ref(row))


def _declaration(db, row, sid, pin):
    out = dict(row)
    ident = out.pop('decl')
    if not sid or not ident:
        return out
    node = _local(db, sid, pin, ident)
    if not node or node['module'] != pin['module'] or any(node[k] != out[k] for k in ('name', 'kind')):
        return out
    out.update(decl=ident, ref=node['ref'], **_actions(node['ref'], pin['label']))
    links = dict(scope='local', incoming=node['incoming'], outgoing=node['outgoing'])
    for direction in ('suppliers', 'users'):
        links[direction] = []
        for i in link_index.unpack(node[direction]):
            other = _local(db, sid, pin, i)
            if not other:
                return out
            links[direction].append({k: other[k] for k in ('id', 'ref', 'module', 'name')})
    out['proof_links'] = links
    return out


def _source(db, result, offset):
    data, = db.execute('SELECT substr(code,1,?) FROM main.shared_item WHERE id=?',
                       (MAX_BYTES+1, result['id'])).fetchone()
    if not isinstance(data, bytes) or len(data) > MAX_BYTES or digest(data) != result['source_sha256']:
        raise ValueError('Shared source unavailable or checksum mismatch')
    if offset > len(data) or (offset < len(data) and data[offset] & 0xc0 == 0x80):
        raise ValueError('Expected a UTF-8 byte boundary in this source')
    end = min(len(data), offset+CODE_PAGE)
    while end < len(data) and data[end] & 0xc0 == 0x80:
        end -= 1
    result.update(code=data[offset:end].decode('utf-8'), code_bytes=len(data),
                  code_offset=offset, code_sha256=result['source_sha256'],
                  code_truncated=end < len(data), next_code_offset=end if end < len(data) else None)


def find(db, query='', *, project=None, limit=10, offset=0):
    _page(limit, offset)
    if (not isinstance(query, str) or len(query) > 12000 or '\0' in query or
            project is not None and (not isinstance(project, str) or not project.strip())):
        raise ValueError('Expected a search string and optional project name')
    q = query.strip()
    result = dict(query=q, project=project, items=[], total=0, limit=limit, offset=offset)
    with _transaction(db):
        if not _installed(db, 'shared_item'):
            return result
        args = dict(q=q, project=project, now=time.time(), limit=limit, offset=offset)
        result['total'] = db.execute(_MATCH+' SELECT count(*) FROM hits', args).fetchone()[0]
        rows = _rows(db, _MATCH+' SELECT '+_FIELDS+""", h.declaration_count,
            (SELECT d.name FROM main.shared_decl d WHERE d.item=i.id AND :q<>'' AND
             (instr(lower(d.name),lower(:q)) OR instr(lower(d.statement),lower(:q)))
             ORDER BY d.name=:q DESC,d.line,d.name LIMIT 1) AS matched_name
            FROM hits h JOIN main.shared_item i ON i.id=h.id
            ORDER BY h.priority,i.created DESC,i.id LIMIT :limit OFFSET :offset""", args)
        result['items'] = [_describe(db, row)[0] for row in rows]
    return result


def inspect(db, item, *, limit=20, offset=0, include_code=False, code_offset=0):
    _page(limit, offset)
    if not isinstance(item, str) or not re.fullmatch('[a-f0-9]{64}', item):
        raise ValueError('Expected a 64-digit lowercase hexadecimal item ID')
    if (type(include_code) is not bool or type(code_offset) is not int or
            code_offset < 0 or (code_offset and not include_code)):
        raise ValueError('Expected include_code and a nonnegative byte offset')
    with _transaction(db):
        row = _installed(db, 'shared_item') and _rows(db,
            'SELECT '+_FIELDS+' FROM main.shared_item i WHERE i.id=:id AND '+_ACTIVE,
            dict(id=item, now=time.time())).fetchone()
        if not row:
            raise ValueError('Expected an active shared item')
        result, sid = _describe(db, row)
        total, = db.execute('SELECT count(*) FROM main.shared_decl WHERE item=?', (item,)).fetchone()
        rows = _rows(db, """SELECT name,line,kind,decl,substr(statement,1,480) AS statement,
                                    length(statement)>480 AS statement_truncated
                             FROM main.shared_decl WHERE item=?
                             ORDER BY line,name,decl LIMIT ? OFFSET ?""", (item, limit, offset))
        result.update(total=total, limit=limit, offset=offset,
                      declarations=[_declaration(db, r, sid, result.get('pin')) for r in rows])
        if include_code:
            _source(db, result, code_offset)
        return result
