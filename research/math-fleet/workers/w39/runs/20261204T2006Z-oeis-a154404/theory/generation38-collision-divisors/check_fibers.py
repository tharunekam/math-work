from math import gcd,lcm
from collections import defaultdict,Counter
from fractions import Fraction as Q
from vector_profiles import conditional_buckets,conditional_profiles
from collision_profile import H,fib
import random
rng=random.Random(20261210);checks=0;masschecks=0
for P in range(182,601,2):
    R=H(P)
    if R<=1:continue
    for d,ms in [(12,[1,2,4]),(24,[3,6,9,12])]:
        coords=[(m,a) for m in ms for a in range(d) if gcd(a,d)==1];L=lcm(P,d)
        den,g=conditional_buckets(P,coords,d)
        for j,(m,a) in enumerate(coords):
            units=[u for u in range(a,L,d) if gcd(u,L)==1];q=Counter()
            for u in units:
                s=m*u%P
                if fib(s)[0]%R==0:continue
                t=(-s)%P if s%2 else (P//2-s)%P if P%4==0 else s
                q[min(s,t)]+=1
            want={s:Q(v,len(units)) for s,v in q.items()};got={s:Q(v[j],den) for s,v in g.items() if v[j]}
            assert got==want,(P,d,m,a);checks+=1
        den,parts=conditional_profiles(P,coords,d,R)
        weights=[rng.randrange(6) for _ in coords];W=sum(weights)
        # Factor the cofactor only where cheap and verify exact max at each small divisor.
        for p in range(3,10000,2):
            if R%p or any(p%d==0 for d in range(2,int(p**.5)+1)):continue
            part=next(vs for r,vs in parts if r%p==0)
            mass=Q(max(sum(a*b for a,b in zip(v,weights)) for v in part),den*W)
            hist=defaultdict(Q)
            for (m,a),w in zip(coords,weights):
                units=[u for u in range(a,L,d) if gcd(u,L)==1]
                for u in units:hist[fib(m*u%P)[0]%p]+=Q(w,W*len(units))
            assert mass==max((v for r,v in hist.items() if r),default=Q(0));masschecks+=1
print('Conditional vector coefficients checked:',checks,'exact prime mass checks:',masschecks)
