"""Independent projective-height and signed-point enumeration for index four."""
from collections import Counter
from fractions import Fraction as F
from math import gcd,comb
from pathlib import Path
import sys
import sympy as sy
import numpy as np

root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'algebra'))
from full_grid_index_audit import u,point,forms,plus


def three_power(n):
    n=abs(n)
    assert n
    while n%3==0:
        n//=3
    return n==1


def simultaneous(c,d,mod,step=1):
    count=0
    for start in range(0,mod,step*65536):
        z=np.arange(start,min(start+step*65536,mod),step,dtype=np.int64)
        good=np.ones(z.size,dtype=bool)
        for poly in (c,d):
            h=np.zeros(z.size,dtype=np.int64)
            for a in reversed(poly):
                h=(h*z+(a%mod))%mod
            good&=(h==0)
        count+=np.count_nonzero(good)
    return count


def real_cells(A,B,threshold):
    d=len(A)-1
    def certify(a,c,s,powers,scale):
        # Coefficients of s^d a((c+t)/s) for |t|<=1.
        row=[sum(a[j]*comb(j,i)*powers[j-i]*scale[d-j] for j in range(i,d+1)) for i in range(d+1)]
        lower=abs(row[0])-sum(map(abs,row[1:]))
        return lower*threshold.denominator>threshold.numerator*scale[d]
    def visit(c,s):
        powers=[c**i for i in range(d+1)]
        scale=[s**i for i in range(d+1)]
        if any(certify(a,c,s,powers,scale) for a in (A,B)):
            return 1
        assert s<2**16
        return visit(2*c-1,2*s)+visit(2*c+1,2*s)
    return visit(0,1)


def certify():
    X,Y=point(4)
    R=forms(Y/X)
    upper=max(sum(map(abs,p)) for p in R)
    assert len(R[0])-1==16 and upper==83
    for n,degree,cap,exponent in ((3,24,5,6),(-3,24,4,6),(5,40,2,10),(-5,39,1,10),(6,48,1,12),(-6,48,1,12)):
        A,B=forms(point(n)[0]/X)
        assert len(A)-1==degree
        P,Q=(sy.Poly.from_list(v[::-1],u) for v in (A,B))
        assert three_power(int(P.resultant(Q))) and three_power(gcd(A[-1],B[-1]))
        counts=[]
        for e in (exponent,exponent+1):
            mod=3**e
            counts.append((simultaneous(A,B,mod),simultaneous(A[::-1],B[::-1],mod,3)))
        assert sum(counts[0]) and not sum(counts[1])
        threshold=F(upper*3**exponent,(cap+1)**(degree-16))
        cells=[real_cells(A,B,threshold),real_cells(A[::-1],B[::-1],threshold)]
        print("index",n,"map degree",degree,"v3 gcd",exponent,"finite/infinity survivors at e,e+1",counts,"real chart cells",cells,"proved cap",cap,flush=True)


def census():
    tally=Counter()
    actual=[]
    for b in range(1,6):
        for a in range(-5,6):
            if a in (0,b,-b) or gcd(a,b)>1:continue
            G=(F(1),F(a,b))
            pts={1:G}
            for j in range(2,7):
                i=j//2
                pts[j]=plus(pts[i],pts[j-i],lambda value:value)
            for n in range(1,7):
                x,y=pts[n]
                pts[-n]=(-y,-x)
            lo,hi=pts[4]
            if not lo or hi/lo<=1:continue
            r=hi/lo
            neighbors=[]
            for n,(v,w) in pts.items():
                if abs(n)==4:continue
                s=v/lo
                if s>1 and s.numerator<=r.numerator:
                    assert w/lo>0 and (w/lo)**3==r**3+s**3-1
                    neighbors.append((n,s))
            tally[len(neighbors)]+=1
            if neighbors:actual.append((G[1],r,neighbors))
    assert tally=={0:12,1:1}
    print("signed index-4 positive pivots",dict(tally),"one-neighbor control",actual)

if __name__=='__main__':
    certify()
    census()
