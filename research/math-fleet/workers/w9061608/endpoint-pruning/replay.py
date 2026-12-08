"""Replay the 19 archived certificates and check every candidate endpoint with the reference search."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent.parent
pristine = (base / "two-hop/replay.mjs").read_text()
old = "const bit=x&-x;live=sweep(left-1,31-Math.clz32(bit),used|bit,live);"
new = """const bit=x&-x,w=31-Math.clz32(bit);
       if (!(rows[w] & ~(used|bit))) {
         score.deadChildren=(score.deadChildren??0)+1;
         continue;
       }
       live=sweep(left-1,w,used|bit,live);"""
if pristine.count(old) != 1:
    raise ValueError("expected the pinned two-hop DFS branch")
program = pristine.replace(old, new)
with tempfile.TemporaryDirectory() as tmp:
    staged = Path(tmp) / "replay.mjs"
    staged.write_text(program)
    out = subprocess.check_output(["node", str(staged), str(Path(sys.argv[1]).resolve())])
rows = json.loads(out)
baseline = json.loads((base / "two-hop/profile.json").read_bytes())
if len(rows) != 19 or len(baseline) != 19:
    raise ValueError("expected orders 3 through 21")
for old, new in zip(baseline, rows):
    for key in ("order", "nodes", "maskChecks", "copies", "identity", "sparse", "stages",
                "oldEdges", "freshEdges", "marks", "stack", "scans"):
        assert new[key] == old[key], (old["order"], key)
    assert old["dfs"] - new["dfs"] == new.get("deadChildren", 0)
print(json.dumps(rows, indent=2))
