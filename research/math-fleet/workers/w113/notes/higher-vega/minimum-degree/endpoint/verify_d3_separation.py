"""Exact extremal D3-without-D4 classification within the twelve-slot support census."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from functools import lru_cache
from pathlib import Path
import json

BASE=Path(__file__).resolve().parent
def data(name):
    return json.loads((BASE/name).read_text())

def adj(T):
    return [sum((int(not a&b)<<j) for j,b in enumerate(T)) for a in T]

def verify_sequence_classes(cells):
    survivors=[]
    witnesses={}
    for case in cells:
        rows=adj(case['types'])
        for seq in combinations_with_replacement(range(len(rows)),6):
            if all(sum((row>>j)&1 for j in seq)<=2 for row in rows):
                witnesses[case['mask']]=seq
                break
        else:
            survivors.append(case['mask'])
    assert survivors==[85,170] and len(witnesses)==21
    A,B=[next(c for c in cells if c['mask']==x) for x in survivors]
    perm=[3,4,2,1,0,10,11,13,12,15,14,5,7,6,8,9]
    assert sorted(perm)==list(range(16))
    assert all(bool(A['types'][i]&A['types'][j])==bool(B['types'][perm[i]]&B['types'][perm[j]]) for i in range(16) for j in range(16))
    Bcorners={tuple(v[perm[i]] for i in range(16)) for v in B['vertices']}
    assert Bcorners==set(map(tuple,A['vertices']))
    return A,witnesses

def multiply(a,b,c,d):
    return a*c,b*c+a*d,b*d

@lru_cache(None)
def interval(r,s,a,b):
    lo,hi=F(0),F(1)
    for h,k in [(r,s),(a-r,b-s)]:
        if k>0:
            lo=max(lo,F(-h,k))
        elif k<0:
            hi=min(hi,F(-h,k))
        elif h<0:
            return None
    return (lo,hi) if lo<=hi else None

def verify_profile(c):
    T=c['types']
    rows=adj(T)
    u,v=[[int(12*F(x)) for x in w] for w in c['vertices']]
    assert all(F(x)==F(a,12) for w,vec in zip(c['vertices'],[u,v]) for x,a in zip(w,vec))
    assert all(x in (0,1) and y in (0,1) and x+y for x,y in zip(u,v))
    assert sum(i*j for i,j in zip(u,v))==8
    for w in [u,v]:
        assert sum(w)==12 and all(sum(w[j] for j in range(16) if r>>j&1)==4 for r in rows)
    a=u
    b=[y-x for x,y in zip(u,v)]
    n=1<<16
    ma=[0]*n
    mb=[0]*n
    E=[(0,0,0)]*n
    polynomials=set()
    choices=0
    independent=[]
    for m in range(n):
        if m:
            bit=m&-m
            j=bit.bit_length()-1
            h=m^bit
            ma[m]=ma[h]+a[j]
            mb[m]=mb[h]+b[j]
            q=multiply(a[j],b[j],ma[h&rows[j]],mb[h&rows[j]])
            E[m]=tuple(x+y for x,y in zip(E[h],q))
        if all(not(rows[j]&m) for j in range(16) if m>>j&1):
            independent.append(m)
        rest=(n-1)^m
        while rest:
            bit=rest&-rest
            rest^=bit
            j=bit.bit_length()-1
            dom=interval(6-ma[m],-mb[m],a[j],b[j])
            if dom is None:
                continue
            choices+=1
            q=multiply(6-ma[m],-mb[m],ma[m&rows[j]],mb[m&rows[j]])
            coef=tuple(x+y for x,y in zip(E[m],q))
            polynomials.add((*coef,*dom))
    # The entire witness consists of full fibres 1,3,4,5,6,7,8,9.
    assert ma[1018]==6 and mb[1018]==0 and E[1018]==(2,1,-1)
    for k,l,m,L,R in polynomials:
        k-=2
        l-=1
        m+=1
        tests=[L,R]
        if m>0:
            q=F(-l,2*m)
            if L<q<R:
                tests.append(q)
        assert all(k+l*t+m*t*t>=0 for t in tests)
    # Maximum independent weight is four on the unnormalized twelve-mass scale.
    assert max(ma[h] for h in independent)==max(ma[h]+mb[h] for h in independent)==4
    assert any(ma[h]==4 and mb[h]==0 for h in independent)
    return dict(feasible_full_set_pivot_policies=choices,distinct_interval_polynomials=len(polynomials),
                exact_unnormalized_profile='2+t-t^2',normalizing_divisor=144,maximum_sparse_half='1/64',
                independence_ratio='1/3',weighted_degree='1/3',optimal_full_fibre_mask=1018)

if __name__=='__main__':
    C,w=verify_sequence_classes(data('landmark-six-clipped.json'))
    print(json.dumps(dict(surviving_supports=[85,170],excluded_support_witnesses=w,
          quotient_isomorphism=[3,4,2,1,0,10,11,13,12,15,14,5,7,6,8,9],profile=verify_profile(C)),sort_keys=True))
