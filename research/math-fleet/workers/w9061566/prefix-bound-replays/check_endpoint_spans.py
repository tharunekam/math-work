"""Exact integer replay using the sharper loss at the ten extreme sums."""
import json
import sys
from pathlib import Path

from check_spans import check

ROOT = Path(__file__).resolve().parent

if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "endpoint-span-certificates.json"
    rows = json.loads(path.read_text())
    assert len(rows) == len({r["points"] for r in rows})
    print(json.dumps([check(row, min(16*row["points"], 88)) for row in rows], indent=2))
