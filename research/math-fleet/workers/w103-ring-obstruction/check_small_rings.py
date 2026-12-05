"""Enumerate rings, principal ideals, quotient cosets, and all colliding table rectangles."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from hashlib import sha256
from math import gcd
import json

def audit(name, values, zero, one, a, add, sub, mul):
    ideal={mul(a,z) for z in values}
    assert a != zero and one not in ideal and zero in ideal and a in ideal
    rows=defaultdict(list);cols=defaultdict(list)
    for x in values:
        coset=frozenset(add(x,i) for i in ideal)
        rows[coset].append(x);cols[mul(a,x)].append(x)
    assert len(cols)==len(ideal) and len(rows)*len(cols)==len(values)
    assert 2*len(rows)<=len(values) and 2*len(cols)<=len(values)
    count=0
    for row in rows.values():
        for x,y in product(row,repeat=2):
            for col in cols.values():
                for u,v in product(col,repeat=2):
                    assert mul(sub(y,x),sub(v,u))==zero
                    assert sub(mul(y,u),mul(x,u))==sub(mul(y,v),mul(x,v))
                    count+=1
    assert count==len(values)**3
    return {'ring':name,'order':len(values),'nonzero_nonunit':a,'row_colors':len(rows),
            'column_colors':len(cols),'rectangles_checked':count}

out=[]
for n in range(4,31):
    a=next((d for d in range(2,n) if gcd(n,d)>1),None)
    if a is not None:
        out.append(audit('Z/'+str(n),list(range(n)),0,1,a,
                         lambda x,y:(x+y)%n,lambda x,y:(x-y)%n,lambda x,y:(x*y)%n))
for p,q in [(2,2),(2,3),(2,4),(3,3),(3,4)]:
    vals=list(product(range(p),range(q)))
    component=lambda fn: lambda x,y:(fn(x[0],y[0])%p,fn(x[1],y[1])%q)
    out.append(audit('Z/'+str(p)+' x Z/'+str(q),vals,(0,0),(1,1),(0,1),
                     component(lambda x,y:x+y),component(lambda x,y:x-y),component(lambda x,y:x*y)))
for p in (2,3):
    vals=list(product(range(p),repeat=2))
    out.append(audit('dual numbers F_'+str(p),vals,(0,0),(1,0),(0,1),
                     lambda x,y:((x[0]+y[0])%p,(x[1]+y[1])%p),
                     lambda x,y:((x[0]-y[0])%p,(x[1]-y[1])%p),
                     lambda x,y:((x[0]*y[0])%p,(x[0]*y[1]+x[1]*y[0])%p)))
root=Path(__file__).resolve().parent
report={'examples':out,'rings':len(out),'rectangles_checked':sum(o['rectangles_checked'] for o in out),
        'program_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'lean_sha256':sha256((root/'RingColors.lean').read_bytes()).hexdigest()}
(root/'enumeration.json').write_text(json.dumps(report,indent=2)+'\n')
print(report['rings'],report['rectangles_checked'],flush=True)
