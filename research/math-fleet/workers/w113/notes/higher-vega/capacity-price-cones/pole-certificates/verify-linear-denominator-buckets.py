from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
from itertools import combinations
from math import ceil
import json

def coassigned(weights,D,i,j,den):
    a,b=sorted((weights[i],weights[j])); K=[ceil(F(5*D*x,den)) for x in weights]
    if max(K[i],K[j])==1:return F(1),False
    assert a+b<=den//10
    good=F(0);overflow=False
    for h in range(1,min(K[i],K[j])+1):
        law={0:F(1)}
        for k,z in enumerate(weights):
            if k in (i,j) or K[k]<h:continue
            nxt=defaultdict(F);prob=F(1,K[k])
            for q,v in law.items():
                nxt[q]+=v*(1-prob);nxt[q+z]+=v*prob
            law=dict(nxt)
        retained=sum(v for q,v in law.items() if 2*(a+b+q)<=den)
        assert retained>=F(1,2)
        if retained<1:overflow=True
        good+=retained/(K[i]*K[j])
    assert good>=F(den,20*D*b)
    return good,overflow

patterns=[(24,100,[1,2,3,4,5,1,2,3,4,5,1,2,3,4,5]),
          (48,100,[5]*16+[4]*8+[1]*4),
          (72,200,[1,2,3,4,5,6,7,8,9,10]*3),
          (120,1000,[1]*12+[2]*8+[5,10,20,30,40,50]*5),
          (40,100,[4]*18+[5]*9)]
count=over=0;small=0
for D,den,Z in patterns:
    assert all(0<z<=F(den,20) for z in Z) and len(Z)<=D
    cache={}
    for i,j in combinations(range(len(Z)),2):
        key=tuple(sorted((Z[i],Z[j])))
        if key not in cache:cache[key]=coassigned(Z,D,i,j,den)
        e,ov=cache[key];a,b=sorted((F(Z[i],den),F(Z[j],den)))
        if b<=F(1,5*D):assert e==1;small+=1
        else:assert e*a*b>=a*(1-b)/(20*D)
        count+=1;over+=int(ov)
mid=0
for m in range(1,41):
    A=F(m,80)
    for n in range(1,20):
        u=F(n,20)
        assert min(A*u,(1-A)*(1-u))>=A*(1-u)/19
        for t in range(1,20):
            v=F(t,20)
            assert min(u*v,(1-u)*(1-v))>=min(u*(1-v),v*(1-u))/19
            mid+=1
        assert min(A*(1-A),(1-A)*A)>=A*A
assert 2*F(1,20)+F(2,5)==F(1,2) and F(1,5)/F(2,5)==F(1,2)
print(json.dumps({'exact_low_pair_group_probabilities':count,'pairs_with_positive_overload_probability':over,
                  'protected_tiny_pairs':small,'middle_covariance_scalar_checks':mid,'linear_denominator_constant':20},indent=2))
