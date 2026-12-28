"""Optional exact local o200k_base counting. Do not fetch vocabulary on a query."""
from functools import lru_cache
from hashlib import sha256
import os
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
FILENAME="fb374d419588a4632f3f557e76b4b70aebbca790"
DIGEST="446a9538cb6c348e3516120d7c08b09f57c36495e2acfffe59a5bf8b0cfb1a2d"

@lru_cache(maxsize=1)
def local_encoding():
    where=Path(os.environ.get("TIKTOKEN_CACHE_DIR",ROOT/'.data/bpe')).resolve()
    ranks=where/FILENAME
    if not ranks.is_file() or sha256(ranks.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("Missing or changed o200k_base vocabulary. See README token setup or use budget in bytes.")
    try:
        import tiktoken
    except ImportError as exc:
        raise ValueError("Install the optional tokens extra or use budget in bytes.") from exc
    os.environ.setdefault('TIKTOKEN_CACHE_DIR',str(where))
    return tiktoken.get_encoding('o200k_base')

def count(text):
    return len(local_encoding().encode_ordinary(text))
