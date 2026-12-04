#!/usr/bin/env python3
"""Independent controls for the v3 candidate and scale enumeration."""
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

import complete_directions_v3 as v3

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def monotone(a,b,p,q,offsets,dmin):
    k=len(offsets)
    if a*p**k>=b*q**k:
        return []
    def cmp(d):
        f=math.prod(d*p+j for j in offsets)
        g=math.prod(d*q+j for j in offsets)
        return a*f-b*g
    if cmp(dmin)<0:
        return []
    hi=dmin
    while cmp(hi)>0:
        hi *= 3
    lo=dmin
    while lo<hi:
        mid=(lo+hi)//2
        if cmp(mid)>0:
            lo=mid+1
        else:
            hi=mid
    return [lo] if cmp(lo)==0 else []

def main():
    stats=Counter()
    positives=[]
    for k in [3,4,5,6,7,8,9,10,11,12,16,23,25,50,75,100]:
        step,h,offsets,t_num=v3.centered_data(k)
        ratios=v3.all_ratios(k) if k<=12 else v3.sample_ratios(k,5,367)
        for a,b,_ in ratios:
            S=10**24
            L=v3.root_bracket(a,b,k,S)
            C=v3.ceil_div(4*t_num*((L+1)**2-S*S),3*k*(L+1)*S)
            qmax=max(89,2*h+48)
            generated=list(v3.directions(k,L,S,qmax,Counter()))
            gen=set(generated)
            assert len(gen)==len(generated)
            stats['ratio_runs']+=1
            stats['generated']+=len(gen)
            for q in range(1,qmax+1):
                # Direct enumeration using an integer kth root, no determinant or CF.
                pmax=int(v3.integer_nthroot((b*q**k-1)//a,k)[0])
                for p in range(q+1,pmax+1):
                    if math.gcd(p,q)!=1:
                        continue
                    if q<2*h or a*(p*q+C)**k>b*q**(2*k):
                        assert (p,q) in gen,(k,a,b,p,q)
                        stats['brute_required_fractions']+=1
            for p,q in gen:
                if step==2 and (p*q)%2==0:
                    continue
                dmin=(h+q)//q
                expected=monotone(a,b,p,q,offsets,dmin)
                expected=[d for d in expected if step==1 or d%2==1]
                # Include overlapping cases to guarantee the presence of positive controls.
                actual=v3.scale_roots(k,a,b,p,q,L,S,v3.centered_data(k),Counter(),disjoint=False)
                assert expected==actual,(k,a,b,p,q,expected,actual)
                stats['monotone_cross_checks']+=1
                for d in actual:
                    n=(d*q-h)//step-1
                    m=(d*p-h)//step-1
                    assert a*math.prod(range(m+1,m+k+1))==b*math.prod(range(n+1,n+k+1))
                    positives.append((k,n,m))
    assert {(5,4,5),(5,0,1),(5,9,10),(5,14,15)} <= set(positives)
    # Force a crossing inside the coarse root bracket and test the monotone fallback.
    coarse=Counter()
    assert v3.scale_roots(5,1,2,8,7,11,10,v3.centered_data(5),coarse,False)==[1]
    assert coarse['monotone_fallback']==1
    print(json.dumps(dict(source_sha256=digest(Path(v3.__file__)),control_sha256=digest(Path(__file__)),
                          counts=dict(stats),overlapping_product_roots_minimal_sample=positives[:30],
                          coarse_fallback_test=True,all_checks_passed=True),indent=2))
if __name__=='__main__':
    main()
