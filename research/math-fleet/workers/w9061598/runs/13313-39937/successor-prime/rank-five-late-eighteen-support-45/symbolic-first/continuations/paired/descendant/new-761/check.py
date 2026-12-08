import concurrent.futures
import json
import os
from pathlib import Path
import subprocess
import sys

exe, folder, lo_text, hi_text, output = sys.argv[1:]
root = Path(folder).resolve()
out = Path(output).resolve()
out.mkdir(parents=True, exist_ok=True)
families = root / "families.txt"
seeds = root.parent / "new-50" / "trace-seeds.txt"
control = json.loads((root / "reference.json").read_text())
rows = [line.split() for line in families.read_text().splitlines() if line.strip()]
assert len(rows) == 761 and sum(int(row[2]) for row in rows) == 18625

def check(first, end, i, mode, sector):
    name = f"{sector}-{first}-{end}-{i}-{mode}.json"
    target = out / name
    subprocess.run([exe, str(families), str(seeds), str(first), str(end), str(i), mode, sector, str(target)], check=True)
    row = json.loads(target.read_text())
    assert row["first"] == first and row["end"] == end and row["i"] == i
    assert row["gcd"] == "1" and row["method"] == mode
    assert row["intervals"] == sum(int(row[2]) for row in rows[first:end])
    return row

for mode in ["scalar", "quadratic"]:
    row = check(0, 1, 0, mode, "control")
    assert all(row[k] == control[k] for k in ("i", "d", "bits", "result", "gcd"))

lo, hi = int(lo_text), int(hi_text)
assert 0 <= lo < hi <= len(rows)
def paired(task):
    a, b, i = task
    one = check(a, b, i, "scalar", "affine")
    two = check(a, b, i, "quadratic", "affine")
    assert all(one[k] == two[k] for k in ("first", "end", "intervals", "i", "d", "bits", "result", "gcd"))
    print(f"validated {a}:{b} i={i} d={one['d']} intervals={one['intervals']} bits={one['bits']}", flush=True)
    return [a,b,i]
tasks = [(first, min(first+25, hi), i) for first in range(lo,hi,25) for i in range(20)]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    complete = list(pool.map(paired, tasks))
assert complete == [list(x) for x in tasks]
(out/"complete.json").write_text(json.dumps({"first":lo,"end":hi,"intervals":sum(int(row[2]) for row in rows[lo:hi]),"checkpairs":complete},indent=2)+"\n")
