from collections import defaultdict
from math import isqrt,prod
from pathlib import Path
import json

root=Path(__file__).resolve().parent
models=defaultdict(dict);extra=[];nclasses=0;raw=0;known=0
rows=list(map(json.loads,(root/'first-1-8192.jsonl').open()))
assert [r[0] for r in rows]==list(range(1,8193))
for x,n,ycount,points in rows:
    nclasses+=n;raw+=ycount
    assert len(points)==len(dict(points))
    for t,y in points:
        assert 3<=t<=10**200 and y**2==(1+x)*(1+t*x)*(1+(t-1)**2*x)
        models[t][x]=y
        if x in (t-3,) or t==4*(x+1):known+=1
        else:extra.append((t,x,y))
    assert x+3 in dict(points) and 4*(x+1) in dict(points)
rows=[]
for t in sorted({p[0] for p in extra}):
    marks=set(models[t]);
    if t>3:marks.add(t-3)
    if t%4==0 and t>4:marks.add(t//4-1)
    abc=(1,t,(t-1)**2)
    for x in marks:
        yy=prod(1+a*x for a in abc);assert isqrt(yy)**2==yy
    rows.append((abc,sorted(marks)))
with (root/'first-extras.jsonl').open('w') as out:
    for row in rows:print(json.dumps(row,separators=(',',':')),file=out)
print(json.dumps(dict(maximum_x=8192,maximum_parameter='10^200',tested_square_classes=nclasses,
    positive_pell_solutions=raw,standard_occurrences=known,all_occurrences=known+len(extra),
    distinct_parameters=len(models),extra=sorted(extra)),indent=2))
