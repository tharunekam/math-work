"""Second-row direction census; primality classified only below 2^64."""
import exceptional as e
from itertools import combinations
from sympy import isprime
import json

out=[]
for a,b in [(5,2),(11,30),(345,404)]:
    first=e.norm((a,b));X=[e.mul(x,z) for x in e.quotient_seed() for z in [(a,b),(a,-b)]]
    pol,k=e.polys(X);assert k==853 and len(pol)==2581
    candidates=set()
    for u,v in combinations(pol,2):candidates.update(e.directions(*(x-y for x,y in zip(u,v))))
    known=[];unknown=0;forbid={5,13,17,41,first}
    for x,y in candidates:
        p=x*x+y*y
        if p>=2**64:unknown+=1;continue
        if p in forbid or not isprime(p):continue
        vals={A*x*x+B*x*y+C*y*y for A,B,C in pol}
        Z=[e.mul(z,w) for z in X for w in [(x,y),(x,-y)]]
        K,mp,g,R2=e.palette(Z);assert len(vals)==K<len(pol)
        period=5*13*17*41*first*p;assert R2<period*period and g==1
        known.append([K,p,x,y,mp,g])
    known.sort();out.append(dict(first=first,Kbase=k,polynomials=len(pol),pairs=len(pol)*(len(pol)-1)//2,candidates=len(candidates),unknownAbove64=unknown,known=known))
print(json.dumps(out,separators=(',',':')))
