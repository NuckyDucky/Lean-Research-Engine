"""Transactional counts for large local tables. Old and read-only databases work without them."""
from time import perf_counter

TABLES=('decl','edges')


def measure(db):
    return tuple(db.execute('SELECT count(*) FROM '+name).fetchone()[0] for name in TABLES)


def counts(db):
    if db.execute("SELECT 1 FROM sqlite_schema WHERE type='table' AND name='live_totals'").fetchone():
        pair=db.execute('SELECT declarations,nodes FROM live_totals WHERE id=1').fetchone()
        if pair:return tuple(pair)
    return measure(db)


def install(db):
    if db.in_transaction:raise ValueError('Run count maintenance between transactions')
    start=perf_counter()
    try:
        db.execute('BEGIN IMMEDIATE')
        db.execute('CREATE TABLE IF NOT EXISTS live_totals(id INTEGER PRIMARY KEY CHECK(id=1), '
                   'declarations INTEGER NOT NULL,nodes INTEGER NOT NULL)')
        base=measure(db)
        db.execute('INSERT OR REPLACE INTO live_totals VALUES(1,?,?)',base)
        for table,column in zip(TABLES,('declarations','nodes')):
            for event,step in (('INSERT','+1'),('DELETE','-1')):
                db.execute(f'CREATE TRIGGER IF NOT EXISTS live_count_{table}_{event} AFTER {event} ON {table} '
                           f'BEGIN UPDATE live_totals SET {column}={column}{step} WHERE id=1; END')
        if counts(db)!=base:raise ValueError('Unexpected inventory drift')
        db.commit()
    except BaseException:
        db.rollback()
        raise
    return dict(declarations=base[0],nodes=base[1],seconds=round(perf_counter()-start,4))
