"""Exact finite marked obstruction to incompatible right axes within six steps."""
from itertools import product
import json


def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def inv(x):
    a,b,c,d=x
    return d,-b,-c,a


def canon(x):
    return min(x,tuple(-q for q in x))


I=(1,0,0,1);S=(0,-1,1,0);T={e:(1,e,0,1) for e in [1,-1]}
W={e:(2,e,e,1) for e in [1,-1]};E={e:(3,-e,e,0) for e in [1,-1]}
B={canon(I)}
for _ in range(6):
    B|={canon(mul(x,j)) for x in B for j in [S,T[1],T[-1]]}
results=[]
for e in [1,-1]:
    for name,A in [('W+',W[1]),('W-',W[-1]),('E'+str(-e),E[-e])]:
        J=T[-e];v=J
        for k in range(1,80):
            v=mul(v,A)
            if any(mul(z,W[e])==mul(W[e],z) for z in [mul(v,inv(u)) for u in B]):
                continue
            results.append(dict(e=e,excluded_type=name,power=k,
                                right_endpoint=v,max_abs=max(map(abs,v))))
            break
        else:
            raise AssertionError('no separating power')
print(json.dumps(dict(projective_ball6=len(B),tests=results),separators=(',',':')))
