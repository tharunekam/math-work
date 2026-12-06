import json
from pathlib import Path
import sys

rows=json.loads(Path("candidate-bounds.json").read_text())
records={(r["b"],r["j"]): r for r in rows}
expected={(b,j) for b in (1,2,5,10) for j in range(10,26)}
assert len(rows)==64 and set(records)==expected
parameters=Path("independent-input.txt").read_text().splitlines()
assert len(parameters)==64
seen=set()
for line in parameters:
    b,j,h,limit=map(int,line.split())
    assert (b,j) in expected and (b,j) not in seen
    assert h==b*3**(j+1) and limit==100000*h
    seen.add((b,j))
seen=set()
positives=0
for line in Path(sys.argv[1]).read_text().splitlines():
    b,j,*values=map(int,line.split())
    assert (b,j) in expected and (b,j) not in seen
    assert sorted(values)==sorted(map(int,records[(b,j)]["candidates"]))
    positives+=len(values)
    seen.add((b,j))
assert seen==expected and positives==30
print("64 independent matrix searches, 30 exact positive moduli recovered")
