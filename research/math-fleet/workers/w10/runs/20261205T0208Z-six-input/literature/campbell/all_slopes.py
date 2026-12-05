"""Complete rational-contact and all integer-slope enumeration for six bounded marks."""
import sys,json
from math import gcd,isqrt,prod
from itertools import combinations
from contact import data,analyze

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def relation(xs):
    D,P2,P1,P0,E,K0,K1=data(xs)
    if not E:return None
    cols=[(E*E,-2*E*P0,K0),(2*E*P0,-2*(K0+E*P1),K1),(K0+2*E*P1,-2*(K1+E*P2),-2*D*E),(K1+2*E*P2,2*D*E,0)]
    h=[(-1)**i*det(*(cols[:i]+cols[i+1:])) for i in range(4)]
    if not any(h):
        import sympy
        row=sympy.Matrix(cols).T.nullspace()[0]
        multiple=prod(v.q for v in row)
        h=[int(v*multiple) for v in row]
    g=gcd(*h);h=[s//g for s in h]
    if next(s for s in reversed(h) if s)<0:h=[-s for s in h]
    assert all(sum(v*cols[i][j] for i,v in enumerate(h))==0 for j in range(3))
    return h

def blocked(h,a):
    H,I,J,K=h
    return ((K*a+3*J)*a+3*I)*a+H>0 and (K*a+2*J)*a+I>=0 and K*a+J>=0 and K>=0

def cap(h):
    if blocked(h,1): return 0
    hi=2
    while not blocked(h,hi):hi*=2
    lo=hi//2
    while hi>lo+1:
        m=(lo+hi)//2
        if blocked(h,m):hi=m
        else:lo=m
    return hi-1

def main():
    X=int(sys.argv[1]);st=dict(X=X,domain='all six distinct positive marks bounded by X, all rational rho and positive distinct integer slopes',sextets=0,degenerate=0,possible=0,maxCap=0,leastSlopes=0,squareProduct=0,charts=0,positiveRatio=0,squareConstant=0,hits=[])
    for marks in combinations(range(1,X+1),6):
        st['sextets']+=1
        h=relation(marks)
        if h is None:st['degenerate']+=1;continue
        amax=cap(h)
        st['possible']+=int(amax>0);st['maxCap']=max(st['maxCap'],amax);st['leastSlopes']+=amax
        for a in range(1,amax+1):
            p=prod(1+a*x for x in marks);v=isqrt(p)
            if v*v==p:st['squareProduct']+=1;analyze(marks,a,st)
    print(json.dumps(st))
if __name__=='__main__':main()
