"""Check the Singer crop by independent sum-collision and difference profiles."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
import json


def crop():
    q=1193
    parent=q*q+q+1
    x,y,z=1,0,0
    exponents=[]
    for n in range(parent):
        if not z:
            exponents.append(n)
        x,y,z=(4*z)%q,(x+z)%q,y
    assert len(exponents)==q+1
    omitted,cut=496308,507128
    A=sorted((a-cut)%parent for a in exponents if a!=omitted)
    M=q*q-q+1
    D={b-a for a,b in combinations(A,2)}
    assert len(D)==q*(q-1)//2
    r=sum(d in D and M-d in D for d in range(1,(M+1)//2))
    S={a+b:int(a==b) for a,b in combinations_with_replacement(A,2)}
    assert len(S)==q*(q+1)//2
    sums=Counter(S[lo]+S[lo+M] for lo in S if lo+M in S)
    assert sums[2]==0 and 2*sums[0]+sums[1]==r
    return dict(K=q,diameter=max(A)-min(A),M=M,gap=M-max(A)+min(A),doubles=r,
                four_distinct_endpoints_sum_collisions=sums[0],
                three_endpoints_sum_collisions=sums[1])

print(json.dumps(crop(),indent=2))
