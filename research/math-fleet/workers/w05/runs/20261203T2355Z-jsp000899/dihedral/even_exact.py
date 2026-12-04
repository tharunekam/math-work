"""Outward-interval and exact cyclotomic certificate for arbitrary point
extensions of a full regular even polygon, up to total cardinality 2m+1.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from mpmath import iv
from sympy import QQ
from two_rings import distinct_lb, trig_cos
from odd_exact import separated


def run(m):
    assert m>=4 and m%2==0
    h=m//2
    c=[trig_cos(2*j+1,m) for j in range(h)]
    a=[2-2*trig_cos(2*j,m) for j in range(1,h+1)]
    intercepts=[]
    for u,v in combinations(range(m),2):
        # Chord line normal has angle (u+v+1)*pi/m. If the
        # normal is vertical its chord never meets the real axis.
        if (2*(u+v+1))%(2*m)==m:
            continue
        X=trig_cos(v-u,m)/trig_cos(u+v+1,m)
        intercepts.append((X,u,v))
    @lru_cache(None)
    def field():
        K=QQ.cyclotomic_field(2*m)
        w=[K.unit**j for j in range(2*m)]
        ts=[w[2*j+1]+w[-2*j-1] for j in range(h)]
        aa=[2-w[2*j]-w[-2*j] for j in range(1,h+1)]
        return K,w,ts,aa
    @lru_cache(None)
    def exact_intercept(u,v):
        K,w,ts,aa=field()
        return (w[2*u+1]+w[2*v+1])/(K.one+w[(2*(u+v+1))%(2*m)])
    def collinear(r,i,j,sgn):
        for X,u,v in intercepts:
            if separated(r,X):continue
            K,w,ts,aa=field()
            x=exact_intercept(u,v)
            if x*x-ts[j]*x+1-aa[i]:continue
            if (sgn==1 and c[j].b<X.a) or (sgn==-1 and X.b<c[j].a) or not (2*x-ts[j]):
                return True
        return False
    stats=Counter()
    rows=[]
    unresolved=[]
    for i,A in enumerate(a):
        for j,B in enumerate(c):
            disc=B*B-1+A
            if disc.b<0:
                stats['nonreal_polynomial']+=1
                continue
            if disc.a<=0:
                K,w,ts,aa=field()
                assert not (ts[j]*ts[j]-4+4*aa[i])
                root=iv.mpf(0); signs=[1]
            else:
                root=iv.sqrt(disc); signs=[-1,1]
            for sgn in signs:
                r=B+sgn*root
                if r.b<0:continue
                if r.a<=0:
                    K,w,ts,aa=field()
                    assert not (aa[i]-1)
                    assert not ts[j] or (sgn==-1 and B.a>0) or (sgn==1 and B.b<0)
                    stats['center']+=1
                    continue
                C=[1+r*r-2*r*x for x in c]
                count=distinct_lb(a+C)
                if count<m-1:
                    if collinear(r,i,j,sgn):
                        stats['seed_collinear_root']+=1
                        continue
                    unresolved.append(['low_individual_palette',i,j,sgn,count])
                    continue
                stats['single_match_root']+=1
                moment1=h*(1+r*r)-A
                moment2=h*(1+r*r)**2+2*h*r*r-A*A
                rows.append(((i,j,sgn),r,moment1,moment2,C))
    for L,R in combinations(rows,2):
        if separated(L[2],R[2]):stats['distinct_extras_sum']+=1
        elif separated(L[3],R[3]):stats['distinct_extras_sum_squares']+=1
        elif distinct_lb(a+L[4]+R[4])>=m:stats['distinct_extras_direct']+=1
        elif any(collinear(row[1],*row[0]) for row in (L,R)):stats['collinear_pair']+=1
        else:unresolved.append(['pair',L[0],R[0]])
    return {'m':m,'precision':iv.dps,'stats':dict(stats),'unresolved':unresolved}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('orders',nargs='+',type=int)
    for m in p.parse_args().orders:
        print(json.dumps(run(m)),flush=True)
