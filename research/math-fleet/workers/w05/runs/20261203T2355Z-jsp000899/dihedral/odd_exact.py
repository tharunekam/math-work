"""Outward real intervals and exact cyclotomic checks for freely placed extra
points about a complete regular odd m-gon, through total size 2m+1.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from mpmath import iv
from sympy import QQ
from two_rings import distinct_lb, trig_cos


def separated(a, b):
    return a.b < b.a or b.b < a.a


def run(m):
    assert m % 2 == 1 and m >= 3
    h = m//2
    n = h+1
    c = [trig_cos(2*j,m) for j in range(n)]
    a = [2-2*c[j] for j in range(1,n)]
    ivchords = [(trig_cos(v-u,m)/trig_cos(u+v,m),u,v)
        for u,v in combinations(range(m),2)]
    @lru_cache(None)
    def field():
        K = QQ.cyclotomic_field(m)
        w = [K.unit**j for j in range(m)]
        twoc = [w[j]+w[-j] for j in range(n)]
        aa = [2-x for x in twoc[1:]]
        return K, w, twoc, aa
    @lru_cache(None)
    def exactchord(u,v):
        K,w,twoc,aa=field()
        return (w[u]+w[v])/(K.one+w[(u+v)%m])
    def collinear_branch(r,i,j,sgn):
        # Only a matching exact cyclotomic identity may discard this branch.
        for X,u,v in ivchords:
            if separated(r,X):
                continue
            K,w,twoc,aa=field()
            x=exactchord(u,v)
            if x*x-twoc[j]*x+1-aa[i]:
                continue
            # x is a real root. The signed radius picks the root on one
            # prescribed side of c_j, or the unique double root.
            if (sgn==1 and c[j].b<X.a) or (sgn==-1 and X.b<c[j].a) or not (2*x-twoc[j]):
                return True
        return False
    stats=Counter()
    accepted=[]
    unresolved=[]
    for i,A in enumerate(a):
        for j,B in enumerate(c):
            disc=B*B-1+A
            if disc.b<0:
                stats['nonreal_polynomial']+=1
                continue
            if disc.a<=0:
                K,w,twoc,aa=field()
                assert not (twoc[j]*twoc[j]-4+4*aa[i]), (m,i,j)
                root=iv.mpf(0)
                signs=[1]
            else:
                root=iv.sqrt(disc)
                signs=[-1,1]
            for sgn in signs:
                r=B+sgn*root
                C=[1+r*r-2*r*x for x in c]
                count=distinct_lb(a+C)
                if count<m-1:
                    if collinear_branch(r,i,j,sgn):
                        stats['seed_collinear_root']+=1
                        continue
                    unresolved.append(['low_individual_palette',i,j,sgn,count])
                    continue
                # Root has exactly one coincidence, so parameters (i,j,sgn)
                # uniquely tag it. Other root tuples cannot duplicate this r.
                stats['single_match_root']+=1
                moment1=n*(1+r*r)-r-A
                moment2=n*(1+r*r)**2-2*r*(1+r*r)+(2*n+1)*r*r-A*A
                accepted.append(((i,j,sgn),r,moment1,moment2,C))
    for left,right in combinations(accepted,2):
        if separated(left[2],right[2]):
            stats['distinct_extras_sum']+=1
        elif separated(left[3],right[3]):
            stats['distinct_extras_sum_squares']+=1
        elif distinct_lb(a+left[4]+right[4])>=m:
            stats['distinct_extras_direct']+=1
        else:
            # The extra palettes agree or interval tests could not resolve it.
            # A collinear placement is harmless, but needs exact verification.
            if any(collinear_branch(row[1],*row[0]) for row in (left,right)):
                stats['collinear_pair']+=1
            else:
                unresolved.append(['pair',left[0],right[0]])
    return {'m':m,'precision':iv.dps,'stats':dict(stats),'unresolved':unresolved}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('orders',nargs='+',type=int)
    for m in p.parse_args().orders:
        print(json.dumps(run(m)),flush=True)
