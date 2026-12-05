from pathlib import Path
import json
from math import isqrt
here=Path(__file__).parent
result={}
for name,expected,reverse in [('sections-10.jsonl',441,False),('reverse-20.jsonl',83,True)]:
    rows=list(map(json.loads,(here/name).read_text().splitlines()))
    keys=[tuple(row[k] for k in (('n','torsion') if reverse else ('i','j','e'))) for row in rows]
    if reverse:
        all_keys={(n,e) for n in range(21) for e in range(4)}-{(0,0)}
    else:
        all_keys={(i,j,e) for i in range(11) for j in range(-10,11) if i>0 or j>=0 for e in range(2)}-{(0,0,0)}
    assert len(rows)==expected and set(keys)==all_keys and not any(r.get('pending') for r in rows)
    all_pairs=set()
    extras=set()
    for row in rows:
        for i,j,y in row.get('points',[]):
            t,x=(i,j) if reverse else (j,i)
            n=(1+x)*(1+t*x)*(1+(t-1)**2*x)
            assert x>=1 and t>=3 and n==y*y and y==isqrt(n)
            all_pairs.add((t,x))
            if t!=x+3 and t!=4*x+4:extras.add((t,x))
    result[name]={'complete_sections':len(rows),'polynomial_sections':sum('polynomial' in r for r in rows),
        'largest_cutoff':max(r.get('cutoff',0) for r in rows),
        'finite_positive_pairs_excluding_polynomial_sections':sorted(all_pairs),'nonstandard_pairs_t_x':sorted(extras)}
print(json.dumps(result,indent=2))
