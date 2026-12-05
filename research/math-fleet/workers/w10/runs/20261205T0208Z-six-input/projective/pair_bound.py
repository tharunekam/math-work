"""Effective archimedean bound for common translates of a pair of marks."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, ceil
import json
from pathlib import Path
from sympy import factorint

BASE=Path(__file__).resolve().parent
MODELS=json.loads((BASE.parent/'literature/campbell-chords/curves.json').read_bytes())

def model(row):
    C=int(row['F'][3])
    roots=sorted(C*Q(r) for r in row['roots'])
    assert all(b.denominator==1 for b in roots)
    r=int(roots[1]); A=int(r-roots[0]); B=int(roots[2]-r)
    s=1
    for p,d in factorint(gcd(A,B)).items():s*=int(p)**(d//2)
    A//=s*s; B//=s*s
    def convert(x,y):
        X=(C*Q(x)-r)/s**2;Y=C*Q(y)/s**3
        assert Y**2==(X+A)*X*(X-B)
        return X,Y
    return A,B,[convert(x,y) for x,y in zip(row['xs'],row['ys'])],(C,r,s)

def add(A,B,P,Qp):
    if P is None:return Qp
    if Qp is None:return P
    x,y=P;z,w=Qp
    if x==z and y==-w:return None
    m=(3*x*x+2*(A-B)*x-A*B)/(2*y) if x==z else (y-w)/(x-z)
    t=m*m-(A-B)-x-z
    ans=(t,m*(x-t)-y)
    assert ans[1]**2==(t+A)*t*(t-B)
    return ans

def bound(A,B,marks):
    best=None
    torsion=[None,(Q(-A),Q(0)),(Q(0),Q(0)),(Q(B),Q(0))]
    for (i,P),(j,R) in combinations(enumerate(marks),2):
        limits=[]
        for sign in (-1,1):
            S=add(A,B,P,(R[0],sign*R[1]))
            for T in torsion:
                D=add(A,B,S,T)
                if D is None:break
                if D[0]>=B:limits.append(D[0])
            else:continue
            break
        else:
            if limits:
                X=max(limits)
                # sqrt(x(x+A)) < x + A/2; sqrt((x+A)(x-B)) <= x+(A-B)/2
                # sqrt(x(x-B)) <= x-B/2. Largest real half <= 4x+A-B.
                H=4*X+A-B
                it=(H,i,j,limits)
                if best is None or H<best[0]:best=it
    return best

if __name__=='__main__':
    for k,row in enumerate(MODELS):
        A,B,P,data=model(row);H,i,j,L=bound(A,B,P)
        V=A*(H-B)/(B*(A+B))
        print(k,A,B,data,'component', [int(x>=B) for x,y in P],i,j,'H',float(H),'num',H,'V',float(V),'sqrtV',isqrt(ceil(V)),'D',[str(x) for x in L])
