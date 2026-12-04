"""Factor the exact cubic induced by one input and a choice of factor pair.

For any positive integer input u on F=(ax+1)(bx+1)(cx+1), let
r = sqrt(F(u))/((au+1)(bu+1)). Then each H with r²=((H−u)/(H+u))² provides a cubic through u. Its other rational roots give two candidate inputs on the same curve. No a priori x bound enters a successful split.
"""
from fractions import Fraction as F
from itertools import permutations
from math import isqrt,prod
from pathlib import Path
import sys

def other_roots(S,P):
    delta=S*S-4*P
    if delta<0:return []
    n,d=isqrt(delta.numerator),isqrt(delta.denominator)
    if n*n!=delta.numerator or d*d!=delta.denominator:return []
    return [(S+sign*F(n,d))/2 for sign in (1,-1)]

def closure(coeffs,inputs):
    inputs=set(inputs);direct=set(inputs);todo=list(inputs);pairs={(x[0],x[1],x[2]) for x in permutations(coeffs) if x[0]<x[1]}
    while todo:
        u=todo.pop();sq=prod(A*u+1 for A in coeffs);y=isqrt(sq);assert y*y==sq
        for a,b,c in pairs:
            t=F(c-a-b,a*b);r=F(y,(a*u+1)*(b*u+1))
            if r==1:continue
            for sg in (1,-1):
                H=u*(1+sg*r)/(1-sg*r)
                for v in other_roots(t+2*H-u,(t*H*H+F(4*H,a*b))/u):
                    if v<=0 or v.denominator!=1 or v in inputs:continue
                    v=int(v);sq=prod(A*v+1 for A in coeffs);assert isqrt(sq)**2==sq
                    inputs.add(v);todo.append(v)
    return inputs-direct

if __name__=='__main__':
    cases={}
    for path in map(Path,sys.argv[1:]):
        for line in path.read_text().splitlines():
            a,b,c,k,*xs=map(int,line.split());assert len(xs)==k
            cases.setdefault((a,b,c),set()).update(xs)
    found=0;best=0
    for abc,xs in cases.items():
        new=closure(abc,xs);best=max(best,len(xs|new))
        if new:
            print(*abc,len(xs|new),*sorted(xs|new),sep='\t');found+=1
    print(f'curves={len(cases)} extended={found} max={best}',file=sys.stderr)
