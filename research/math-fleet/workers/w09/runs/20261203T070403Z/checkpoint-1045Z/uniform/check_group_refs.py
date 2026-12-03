"""Independent exact verification of the compressed finite top-block witnesses."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import json

root=Path(__file__).resolve().parent
witness=root/'group-refs-witness.jsonl'
cert=[json.loads(x) for x in witness.read_text().splitlines()]
seen=set();counts=Counter();expected=set()

def choose(n,d):return comb(n,d) if n>=d else 0
def delta(g,d,u,v):
    L=2*u+v
    aa=(g-1)**d*g*g*choose(L,d)
    bb=sum((u if i else g-u)*(v if j else g-v)*choose(L-2*i-j,d)
           for i in [0,1] for j in [0,1])
    return aa-g**d*bb

def all_upper_nonnegative(rows):
    width=len(rows[0])
    prev=[0]*(width+1)
    for row in reversed(rows):
        c=[0]*(width+1)
        for j in reversed(range(width)):c[j]=c[j+1]+row[j]
        prefix=None
        for j in range(width+1):
            prefix=prev[j] if prefix is None else min(prefix,prev[j])
            c[j]+=prefix
        prev=c
    return min(prev)>=0

for g in range(2,40):
    grid=[[[delta(g,d,u,v) for v in range(g+1)] for u in range(g+1)] for d in range(2,3*g+1)]
    caps=[max((u if j==0 else v) for row in grid for u in range(g+1) for v in range(g+1) if row[u][v]<0) for j in (0,1)]
    for n in range(5,229):
        for s in range(n):
            if 2<=g<=min(39,n if n>=40 else n-2) and 0<=2*n-2-2*s<n and 34*(s-1)<31*(n-1):
                expected.add((n,g,s))
    for box in (x for x in cert if x['g']==g):
        assert box['caps']==caps
        a,b=box['lower'];A,B=box['upper']
        uref,vref=box.get('us'),box.get('vs')
        if box['method']=='degree':
            assert len(uref)==A-a+1 and len(vref)==B-b+1 and min(uref+vref)>0
        for k,lo,hi in box['intervals']:
            bcount=2*k-2
            assert lo<=hi and lo>=k and lo>=bcount
            assert max(0,g-k)>=a and max(0,g-hi+bcount)>=b
            assert min(g,lo-k)>=A and min(g,bcount)>=B
            assert min(g,hi-k)<=A or A>=caps[0]
            assert min(g,bcount)<=B or B>=caps[1]
            if uref is not None:
                for i in range(a,A):
                    assert uref[i+1-a]*(i+1)*(k-g+i+1)<=uref[i-a]*(g-i)*(lo-k-i)
                for j in range(b,B):
                    assert vref[j+1-b]*(j+1)*(hi-bcount-g+j+1)<=vref[j-b]*(g-j)*(bcount-j)
            for n in range(lo,hi+1):
                key=(n,g,n-k)
                assert key not in seen
                seen.add(key)
        for ds in grid:
            sub=[row[b:B+1] for row in ds[a:A+1]]
            if all(min(row)>=0 for row in sub):continue
            assert box['method']=='degree'
            rows=[[x*uref[i]*vref[j] for j,x in enumerate(row)] for i,row in enumerate(sub)]
            assert all_upper_nonnegative(rows)
            counts['nontrivial_degree_grids']+=1
        counts[box['method']]+=1
        counts['intervals']+=len(box['intervals'])
assert seen==expected
out=dict(status='passed',covered=len(seen),counts=dict(counts),witness_sha256=sha256(witness.read_bytes()).hexdigest())
(root/'group-refs-independent-review.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
