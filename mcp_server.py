"""Read-only stdio server. Never initialize or index a database on startup."""
import argparse
import json
import os
from pathlib import Path

from engine import Engine
from engine.protocol import serve


def main():
    default = Path(__file__).resolve().parent / ".data/research.db"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=os.environ.get("LEAN_RESEARCH_DB") or default)
    parser.add_argument('--config', type=Path, help='Optional trusted local Lean configuration for checked resolution')
    args = parser.parse_args()
    config = json.loads(args.config.expanduser().read_text('utf-8-sig')) if args.config else {}
    engine = Engine(args.db.expanduser(), readonly=True, config=config)
    try:
        serve(engine)
    finally:
        engine.close()


if __name__ == "__main__":
    main()
