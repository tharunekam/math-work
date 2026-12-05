"""Exact trace-resultant, smooth point, direct fields and small-range coverage."""
import csv
import json
from math import isqrt
from pathlib import Path
from verify import Field,verify
from interpolate import compute
root=Path(__file__).resolve().parent
with (root/'geometry-witnesses.csv').open() as source:
    rows=list(csv.reader(source))
assert len(rows)==26
found={verify(row) for row in rows}
expected={n for n in range(5,103,2) if all(n%p for p in range(2,isqrt(n)+1))}|{9,127}
assert found==expected and all(any(n%s==0 and (n//s)%2 for s in found) for n in range(5,103,2))
anchor=next(row for row in rows if int(row[0])==127)
q=1<<127
assert int(anchor[2])//q==1
assert len({int(v)//q for v in anchor[3:6]})==3 and all(int(v)//q not in (0,1) for v in anchor[3:6])
poly=json.loads((root/'interpolated.json').read_text())
assert poly==compute(8) and (poly['removed_t_power'],poly['degree_in_t'])==(49,113)
assert 127>max(113,9,2) and 2**103>=(19**12+8)**2
k=Field(3,11);d=47
vals=[k.power(v,d)^k.power(v^1,d) for v in range(64)]
assert max(vals.count(a) for a in set(vals))==4
print('26 actual non-real six-input witnesses; complete coverage below 103; 127-degree distinct-trace smooth anchor; exact residual T degree 113; m=3 maximum four')
