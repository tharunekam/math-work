from math import gcd, prod
from functools import reduce
import hashlib, json
A=[(-5582,-3543),(-5518,-1711),(-4861,-4923),(-3543,-5582),(-153,4814),(-2238,-5611),(-5518,-3807),(-3543,2039),(-5611,-3373),(-4861,62),(-3807,1711),(-2238,3373),(-153,-4967),(-3807,-5518),(-5611,-2238),(-5582,-2039)]
B=[(-5314,-4317),(-5633,-3186),(-5186,-4533),(-5314,-997),(-5361,-1138),(-1227,-5389),(-3186,-5633),(-4223,-5361),(-5186,-653),(-3186,2447),(-4223,1138),(-5389,-4162),(-1227,4162),(-5633,-2447),(-5389,-1227),(0,0)]
ps=[7,13,19,109,127]
P=prod(ps)
def N(x,y): return ((2*x-y)**2+3*y*y)//4
roots={p:[r for r in range(p) if (r*r+r+1)%p==0] for p in ps}
assert len(set(A+B))==32 and max(N(*a) for a in A+B)==P
assert all(all(any((x+r*y)%p==0 for r in roots[p]) for p in ps) for x,y in A+B)
L=[N(a[0]-b[0],a[1]-b[1]) for a in A for b in B]
palette=sorted(set(L))
counts=[sum(l%p==0 for l in L) for p in ps]
assert len(palette)==79 and reduce(gcd,palette)==1 and counts==[136]*5
assert 39567 in palette and 384475 in palette and gcd(39567,384475)==1
print(json.dumps(dict(n=16,P=P,R2=P,K=len(palette),edges=len(L),dividing=counts,gcd=reduce(gcd,palette),palette_sha256=hashlib.sha256(','.join(map(str,palette)).encode()).hexdigest(),all_mask_residues=True),sort_keys=True))
