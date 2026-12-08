"""Discard wholly forbidden calibrated seeds and index the remaining exact curves."""
from pathlib import Path
import runpy,json,sys
P=runpy.run_path(str(Path(__file__).with_name("project-four-spokes.py")))
out=[]
for line in sys.stdin:
    row=json.loads(line)
    forced=P["decode"](row.pop("forced"))
    guards=list(map(P["decode"],row.pop("guards")))
    pieces=[f for f,_ in forced.factor()[1] if not any(g%f==0 for g in guards)]
    out.append(dict(**row,allowed=[str(f) for f in pieces]))
assert sum(len(row['descriptions']) for row in out)==440
print(json.dumps(out,separators=(",",":")))
