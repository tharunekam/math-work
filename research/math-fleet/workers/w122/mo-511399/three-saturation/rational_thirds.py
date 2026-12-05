"""Factor the degree-nine tripling equation for the unresolved signed combinations."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
import json,sys
from sympy import Poly,QQ,Symbol
from reverse_points import add

def third_candidates(abc, X):
    a,b,c=abc;e=[-a*b,-a*c,-b*c]
    A=-sum(e);B=sum(u*v for u,v in combinations(e,2));C=-prod(e);t=Symbol('t')
    f=Poly(t**3+A*t**2+B*t+C,t,domain=QQ)
    b2,b4,b6,b8=4*A,2*B,4*C,4*A*C-B*B
    p3=Poly(3*t**4+b2*t**3+3*b4*t**2+3*b6*t+b8,t,domain=QQ)
    p4=Poly(2*t**6+b2*t**5+5*b4*t**4+10*b6*t**3+10*b8*t**2+
            (b2*b8-b4*b6)*t+b4*b8-b6*b6,t,domain=QQ)
    poly=Poly(t-X,t,domain=QQ)*p3**2-4*f*p4
    assert poly.degree()==9 and poly.LC()==1
    roots=[Q(z) for z in poly.ground_roots()]
    out=[]
    for z in roots:
        val=prod(z-r for r in e)
        if val<0:continue
        y0,y1=isqrt(val.numerator),isqrt(val.denominator)
        if y0*y0!=val.numerator or y1*y1!=val.denominator:continue
        y=Q(y0,y1);P=(z,y);triple=add(add(P,P,A,B),P,A,B)
        if triple and triple[0]==X:out.append((z,y,triple[1]))
    return roots,out

def main():
    rows=[]
    for abc,n,total,k,tors,primes,filters,vectors in map(json.loads,open(sys.argv[1])):
        if not vectors:continue
        rootdata={}
        for v,X,Y in vectors:
            if X not in rootdata:rootdata[X]=third_candidates(tuple(abc),Q(X))
            roots,points=rootdata[X];target=Q(Y)
            verified=[]
            for x,y,z in points:
                if z==-target:y=-y
                else:assert z==target
                verified.append([str(x),str(y)])
            rows.append(dict(abc=abc,v=v,target=[X,Y],rational_abscissa_roots=list(map(str,roots)),thirds=verified))
    Path(sys.argv[2]).write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows))
    print(len(rows),'vectors',sum(bool(r['thirds']) for r in rows),'with rational thirds')
if __name__=='__main__':main()
