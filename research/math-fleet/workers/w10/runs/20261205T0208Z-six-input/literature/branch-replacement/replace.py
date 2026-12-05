"""Exact branch replacements through marked coordinates on Sadowski's examples."""
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

def square(n):
    return n>=0 and isqrt(n)**2==n

def fibers(depth):
    for t0,s0 in [(4,27),(47,274)]:
        X,s=33*t0+23,s0
        for _ in range(depth):
            t=(X-23)//33
            assert s*s==33*t*t+46*t+17
            A=(1,12*t+7,12*t*t+19*t+8)
            marks=sorted([t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)])
            assert len(set(marks))==5 and all(x>0 and square(prod(1+a*x for a in A)) for x in marks)
            yield t,A,marks
            X,s=1057*X+6072*s,184*X+1057*s

def scan(t,A,marks,c,bound):
    counts=[0]*6; transfers=set()
    for x,y in combinations(marks,2):
        u=(1+c*x)*y;v=x*(1+c*y);g=gcd(u,v);u//=g;v//=g
        others=sorted(set(marks)-{x,y})
        for n in range(1,bound+1):
            for m in range(-bound,bound+1):
                if gcd(n,m)!=1:continue
                d=v*m*m-u*n*n
                if not d:continue
                h=d+2*n*(u*n-v*m)
                den=x*d*d;num=(1+c*x)*h*h-d*d
                if num in [0]+[q*den for q in A] or num*min(marks)+den<0:continue
                count=2
                for z in others:
                    zz=(den+num*z)*den*(1+c*z)
                    if zz>0 and square(zz):count+=1
                counts[count]+=1
                if count>=3:transfers.add(Fraction(num,den))
    hits=[]
    for C in sorted(transfers):
        ok=[]
        for z in marks:
            h=(1+C*z)/(1+c*z)
            if h>0 and square(h.numerator) and square(h.denominator):ok.append(z)
        assert len(ok)>=3
        hits.append(dict(C=[C.numerator,C.denominator],marks=ok))
    return dict(t=t,A=A,marks=marks,removed=c,bound=bound,trials=counts,transfers=hits)

if __name__=='__main__':
    for t,A,marks in fibers(int(sys.argv[1])):
        for c in (*A,0):print(json.dumps(scan(t,A,marks,c,int(sys.argv[2]))),flush=True)
