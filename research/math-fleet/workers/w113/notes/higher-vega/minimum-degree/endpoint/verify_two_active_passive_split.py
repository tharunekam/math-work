"""Exact endpoint enumeration for the two-active 16-site passive-split template."""
import itertools
import json
from fractions import Fraction as F


def make_template():
    nodes = [(i,kind,z) for i in [0,1] for kind in ['A','B','X']
             for z in ('AB' if kind=='X' else 'NI')]
    nodes += [(2,'A','F'),(2,'B','F'),(2,'X','0'),(2,'X','1')]
    def edge(a,b):
        i,u,l=a
        j,v,k=b
        if u==v=='X':
            if i==j:
                return False
            if i!=2 and j!=2:
                return True
            return int(l)==j if i==2 else int(k)==i
        if 'X' in (u,v):
            if i!=j:
                return False
            if i==2:
                return True
            return (k=='I' or v==l) if u=='X' else (l=='I' or u==k)
        return u!=v and (i!=j or (i!=2 and l==k=='N'))
    g=[sum(1<<j for j,q in enumerate(nodes) if edge(p,q)) for p in nodes]
    w=[(0,2) if z=='I' else (3,1) if z=='F' else (3,-1) for _,_,z in nodes]
    assert all(not (g[i]>>i&1) and all(not(g[j]&g[i]) for j in range(16) if g[i]>>j&1) for i in range(16))
    assert all(g[i]&g[j] or g[i]>>j&1 for i,j in itertools.combinations(range(16),2))
    for i in range(16):
        assert tuple(sum(w[j][d] for j in range(16) if g[i]>>j&1) for d in range(2)) == (12,0)
    return w,g


def interval(a,b,c,d):
    lo,hi=F(0),F(3)
    for k,m in [(a,b),(c,d)]:
        if m>0:
            lo=max(lo,F(-k,m))
        elif m<0:
            hi=min(hi,F(-k,m))
        elif k<0:
            return None
    return (lo,hi) if lo<=hi else None


def main():
    w,g=make_template()
    N=1<<16
    wt=[(0,0)]*N
    quad=[(0,0,0)]*N
    bounds={}
    for m in range(1,N):
        bit=m&-m
        j=bit.bit_length()-1
        p=m^bit
        a,b=w[j]
        t,u=wt[p]
        v,z=wt[p&g[j]]
        d,e,f=quad[p]
        wt[m]=(t+a,u+b)
        quad[m]=(d+a*v,e+a*z+b*v,f+b*z)
    count=0
    candidates=set()
    winner=False
    for m in range(N):
        t,u=wt[m]
        a,b=18-t,-u
        d,e,f=quad[m]
        mask=(N-1)^m
        while mask:
            bit=mask&-mask
            mask^=bit
            j=bit.bit_length()-1
            c,z=w[j]
            key=(a,b,c-a,z-b)
            if key not in bounds:
                bounds[key]=interval(*key)
            rng=bounds[key]
            if rng is None:
                continue
            v,y=wt[m&g[j]]
            co=(d+a*v,e+a*y+b*v,f+b*y)
            candidates.add((co,*rng))
            count+=1
            if (m,j)==(4339,15):
                assert co==(18,6,-4) and rng==(0,3)
                winner=True
    assert winner
    for (d,e,f),lo,hi in candidates:
        A,B,C=d-18,e-6,f+4
        for x in (lo,hi):
            n,s=x.numerator,x.denominator
            assert A*s*s+B*n*s+C*n*n>=0
        if C>0 and lo <= F(-B,2*C) <= hi:
            assert 4*A*C-B*B>=0
    assert F(18+6*F(3,4)-4*F(3,4)**2,1296)==F(1,64)
    print(json.dumps({'actual_feasible_endpoints':count,'distinct_interval_quadratics':len(candidates),
        'cell_adjacency_masks':g,'mass_scale':36,'minimum_numerator_coefficients':[18,6,-4],
        'maximal_minimum':'1/64','maximizing_u':'3/4','maximizing_t':'5/48'},
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
