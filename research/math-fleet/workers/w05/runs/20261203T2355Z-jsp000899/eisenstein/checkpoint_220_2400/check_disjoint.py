"""Compare every answer with direct subset enumeration with a disjoint second diameter."""
import itertools
import math
import subprocess
from pathlib import Path
from verify import audit

root=Path(__file__).resolve().parent
def length2(a,b):
    x,y=a[0]-b[0],a[1]-b[1]
    return x*x+x*y+y*y

def achievable(d,n):
    radius=math.isqrt(2*d)+1
    m=10**9
    for vx in range(1,radius+1):
        for vy in range(vx+1):
            origin,tip=(0,0),(vx,vy)
            if length2(origin,tip)!=d: continue
            domain=[p for p in itertools.product(range(-radius,radius+1),repeat=2)
                    if max(length2(p,origin),length2(p,tip))<=d and p[0]*vy!=p[1]*vx]
            for extra in itertools.combinations(domain,n-2):
                if not any(length2(a,b)==d for a,b in itertools.combinations(extra,2)): continue
                result=audit((origin,tip,*extra))
                lengths=result['distinct_squared_lengths']
                if not result['collinear_triples'] and max(lengths)==d: m=min(m,len(lengths))
    return m

checks=0
for d in (1,3,4,7,9):
    for n in (4,5,6,7):
        minimum=achievable(d,n)
        for k in (1,2,3,4,10):
            text=subprocess.check_output([str(root/'disjoint_search'),str(d),str(d),str(k),str(n),'disjoint'],text=True)
            assert ('WITNESS' in text)==(minimum<=k), (d,n,k,minimum,text)
            checks+=1
print(f'{checks} exact disjoint-diameter comparisons passed.')
