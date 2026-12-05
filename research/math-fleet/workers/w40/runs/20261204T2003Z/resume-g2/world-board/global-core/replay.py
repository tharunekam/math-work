"""Recheck a shared clause pool using the independent all-world bit-parallel verifier."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ["cnf", "seeds", "trees", "pool", "result"]:
    parser.add_argument(name, type=Path)
args = parser.parse_args()
pool = sorted(set(map(int, args.pool.read_text().split())))
assert len(args.seeds.read_text().splitlines()) == len(args.trees.read_text().splitlines()) == 1899
script = Path(__file__).resolve().parent.parent / "global_board.py"
with tempfile.TemporaryDirectory() as work:
    rows = Path(work) / "rows.txt"
    rows.write_text(" ".join(map(str, pool)) + "\n" * 1899)
    command = [sys.executable, str(script), str(args.cnf), str(args.seeds), str(args.trees),
               str(rows), str(args.result), "--group", "1899"]
    subprocess.run(command, check=True)
result = json.loads(args.result.read_bytes())
assert result["total"]["pairs"] == 1899 and result["total"]["worlds"] == 17329
assert result["total"]["distinct_clauses"] == len(pool) and result["groups"] == 1
result["pool_sha256"] = hashlib.sha256(args.pool.read_bytes()).hexdigest()
result["independent_verifier_sha256"] = hashlib.sha256(script.read_bytes()).hexdigest()
args.result.write_text(json.dumps(result, indent=2) + "\n")
