"""Threefold lift preserving all Q3 triangle realizability, scalar classes and strictness."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from ternary_local_adaptation import valuation,local_square,resquare,heron,is_rational_square
import json
from pathlib import Path

def color(k,N):
    s=min(k%N,(-k)%N)
    return 1 if s==2 else s
def types(N):
    return {tuple(sorted((color(y,N),color(z,N),color(y-z,N)))) for y,z in combinations(range(1,N),2)}
def nrm(p):return p[0]**2+3*p[1]**2
def dif(p,q):return (p[0]-q[0],p[1]-q[1])
def radical(x):
    assert is_rational_square(x)
    return F(isqrt(x.numerator),isqrt(x.denominator))
def normpoint(v):
    # argument has none of the side directions of our tiny equilateral triangle
    if valuation(v)%2:
        r=radical(v/3);pt=(-12*r/7,r/7)
    else:
        r=radical(v);pt=(r/7,4*r/7)
    assert nrm(pt)==v;return pt
def summarize(N,U):
    T=types(N)
    rows=[heron(*(U[k] for k in ijk)) for ijk in T]
    assert len(U)==N//2-1
    assert len(set(U.values()))==len(U) and all(1<x<4 for x in U.values())
    assert all(x>0 and local_square(x/3) for x in rows)
    return len(T),max(valuation(x) for x in rows)
def lift(N,U):
    _,oldprec=summarize(N,U)
    M=oldprec+1;e=F(3)**M
    template={}
    for k in range(1,N//2):
        c=color(k,N);v=U[c];p=normpoint(v)
        template[c]=v
        template[N+k]=nrm(dif(p,(e,0)))
        template[N-k]=nrm(dif(p,(e/2,e/2)))
    r=radical(U[N//2]/3)
    template[N//2]=3*r*r+e*e/4
    template[3*N//2]=3*(r-e/2)**2
    template[N]=e*e
    T=types(3*N)
    raw=[heron(*(template[j] for j in tr)) for tr in T]
    assert all(h and local_square(h/3) for h in raw)
    precision=max(valuation(h) for h in raw)+1
    W={k:resquare(v,1+F(i,3*N),1+F(i+1,3*N),precision) for i,(k,v) in enumerate(sorted(template.items()))}
    nr,mx=summarize(3*N,W)
    assert all(valuation(W[k])==valuation(template[k]) for k in W)
    for k in range(1,3*N):
        if not k%2:
            assert valuation(W[color(k,3*N)])%2==0
            assert is_rational_square(W[color(k,3*N)]/(3*W[3*N//2]))
    return W,{'N':3*N,'triangle_types':nr,'new_depth':2*M,'max_H_valuation':mx,
         'lifting_precision':precision,'scalar_labels':len(W),'all_real_strict_Q3_triangles':True,
         'all_perpendicular_squareclasses':True}
if __name__=='__main__':
    j=json.loads((Path(__file__).parent/'ternary_local_adaptation.json').read_text())
    N=18;U={int(k):F(v) for k,v in j['squared_labels'].items()};info=[]
    for _ in range(2):
        U,r=lift(N,U);N*=3;info.append(r)
    print(json.dumps(info,sort_keys=True))
