from collections import Counter
import json
from pathlib import Path
from math import isqrt
from exact import abc, marks

folder=Path(__file__).parent
rows={}
for file in sorted(folder.glob('all150-*.jsonl')):
    for row in map(json.loads,file.open()):
        key=(row['x'],row['family']);assert key not in rows
        rows[key]=row
assert set(rows)=={(x,f) for x in range(1,8193) for f in (1,2)}
result={}
for f,name in [(1,'Sadowski'),(2,'Andrašek')]:
    observed=set();extra=[];t=Counter()
    for x in range(1,8193):
        row=rows[x,f];t.update({s:row[s] for s in ['classes','pell_points','parameters']})
        observed.update((k,x) for k in row['known']);extra+=row['extra']
    expected={(k,x) for k in range(3,105) for x in marks(f,k) if 1<=x<=8192}
    assert observed==expected
    for k,x in observed:
        a,b,c=abc(f,k);v=(1+a*x)*(1+b*x)*(1+c*x);assert isqrt(v)**2==v
    assert not extra
    result[name]=dict(t,known=len(expected),extra=extra)
print(json.dumps(dict(x_min=1,x_max=8192,k_min=3,k_max='10^150',families=result),ensure_ascii=False,indent=2))
with (folder/'all_classes.jsonl').open('w') as out:
    for key in sorted(rows):print(json.dumps(rows[key],separators=(',',':')),file=out)
