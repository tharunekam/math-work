#!/usr/bin/env python3
import json
def factor(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
        p+=1
    if n>1: out[n]=out.get(n,0)+1
    return out
def tau(n):
    ans=1
    for e in factor(n).values(): ans*=e+1
    return ans
qs=[3,5,7,11,13,17]; cases=local=0
for q in qs:
    p2=next(p for p in [5,7,11,13,17,19,23,29] if p!=q)
    for a in range(1,11):
        for b in range(1,4):
            s=2**a*p2**b; t=tau(s*s); n=q*s*s+2*t-2
            assert (n%q==0)==((t-1)%q==0)
            if (2*a+1)%q==0:
                assert t%q==0 and n%q!=0
                local+=1
            cases+=1
print(json.dumps({"cases":cases,"q_values":qs,"local_factor_exclusions":local,
 "all_divisibility_equivalences_pass":True},sort_keys=True))
