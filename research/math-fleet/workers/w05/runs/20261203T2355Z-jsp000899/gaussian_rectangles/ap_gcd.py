"""Seven-distance antipodal extensions of a four-term angular progression.

w=(1+it)/(1-it) for t real, |w|=1. Hull vertices are ±w^(2j), j=0..3.
We handle only projective-step order greater than seven or infinite.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from sympy import Poly, symbols, ZZ, oo


t=symbols('t'); K=ZZ
ZERO=Poly(0,t,domain=K); ONE=Poly(1,t,domain=K)
D=Poly(1+t*t,t,domain=K); M=9
DPOW=[D**j for j in range(15)]


def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def neg(a):return (-a[0],-a[1])
def scale(a,m):return (a[0]*m,a[1]*m)
def rotate(a,k):return (a,(-a[1],a[0]),neg(a),(a[1],-a[0]))[k%4]
def norm(a):return a[0]*a[0]+a[1]*a[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]


@lru_cache(None)
def word(n):
    # Numerator over (1+t²)^|n| of w^n. We evaluate w^n via (1+it)^(2n).
    if n<0:
        u,v=word(-n);return u,-v
    out=(ONE,ZERO)
    for _ in range(2*n):
        u,v=out
        out=(u-v*Poly(t,t),v+u*Poly(t,t))
    return out


@lru_cache(None)
def padded(n):return scale(word(n),DPOW[M-abs(n)])


@lru_cache(None)
def irreducible(p):
    # No nonzero constant has any factors. Only factor membership matters.
    return frozenset(g for g,e in p.factor_list()[1])


def main():
    h=[scale(padded(2*j),2) for j in range(4)]
    hull=h+[neg(v) for v in h]
    old=sorted({norm(sub(p,q)) for p,q in combinations(hull,2)},key=lambda x:str(x.as_expr()))
    assert len(old)==7
    forbidden=set(irreducible(D))
    for q in range(1,8):forbidden.update(irreducible(word(2*q)[1]))
    stat=Counter(); remaining=[]
    for j,k,l,mode in product(range(7),range(2),range(1,4),range(2)):
        A=padded(j+l);B=padded(j-l)
        p=rotate(add(A,B),k) if mode==0 else rotate(sub(A,B),k-1)
        col=[det(p,v) for v in h]
        if any(v.is_zero for v in col):
            stat['identically_collinear']+=1;continue
        factors=None
        for v in hull:
            f=norm(sub(p,v)); matches=[f-d for d in old]
            if any(x.is_zero for x in matches):continue
            possible=set().union(*(irreducible(x) for x in matches))-forbidden
            factors=possible if factors is None else factors&possible
            if not factors:break
        if factors is None:
            stat['generic_unresolved']+=1
            remaining.append({'jklm':[j,k,l,mode],'generic':True});continue
        for f in tuple(factors):
            if any(x.rem(f).is_zero for x in col):
                stat['collinear_irr_factors_removed']+=1;factors.remove(f)
            elif f.count_roots(-oo,oo)==0:
                stat['nonreal_irr_factors_removed']+=1;factors.remove(f)
        if factors:
            remaining.append({'jklm':[j,k,l,mode],'factors':[str(f.as_expr()) for f in sorted(factors,key=str)]})
            stat['residual_templates']+=1
        else:stat['no_feasible_real_parameter']+=1
    print(json.dumps({'templates':84,'stat':stat,'remaining':remaining},sort_keys=True))


if __name__=='__main__':main()
