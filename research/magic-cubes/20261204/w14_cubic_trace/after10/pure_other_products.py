"""Product tests on the three remaining saturated pure-sextic models."""
from array import array
from itertools import combinations_with_replacement
from math import isqrt
from sympy import nthroot_mod,isprime
import numpy as np
from picard_corner_search import add,mul
p=2**61-1
assert isprime(p)
def inv(x):return pow(x%p,-1,p)
def scale(z,P):return P[0]*z*z%p,P[1]*z**3%p
def isog(P,c):
    x,y=P;return (x+4*c*inv(x)**2)%p,y*(1-8*c*inv(x)**3)%p
def ppoint(l,u,D):return 12*D*inv(u-l)%p,36*D*(u+l)*inv(u-l)%p
def short(P,D):return (P[1]**2-P[0]**3+432*D**2)%p==0
def test(r,t,N):
    s=inv(4) if r==-1 else 2
    f=(r*t**6+1)%p;D=f*s%p;w=nthroot_mod(f,3,p)
    if not w or not D:return False
    w=int(w)
    if r==-1:
        H=ppoint((t*t+t-1)*inv(2)%p,(1+t-t*t)*inv(2)%p,D)
        G=scale(w,isog((-w%p,t**3%p),1));a,b,c=2,3,9
    else:
        base=(12*w%p,864*t**3%p) if r==432 else isog((-4*w%p,864*t**3%p),64)
        H=scale(w,base)
        bta=inv(6) if r==432 else -inv(18)
        R=ppoint(bta*inv(t*t)%p,bta*w*inv(t*t)%p,s)
        assert short(R,s)
        G=scale(w,mul(3,R,p));a,b,c=(3 if r==432 else 9),0,18
    assert short(H,D) and short(G,D)
    det=a*c-b*b
    capx=isqrt(c*N//det);capy=isqrt(a*N//det)
    ix=[(i,j) for i in range(-capx,capx+1) for j in range(-capy,capy+1) if 0<a*i*i+2*b*i*j+c*j*j<=N]
    Hs={i:mul(i,H,p) for i in range(-capx,capx+1)};Gs={j:mul(j,G,p) for j in range(-capy,capy+1)};z=[]
    for i,j in ix:
        R=add(Hs[i],Gs[j],p)
        if R is None or R[0]==0:return False
        l=(R[1]-36*D)*inv(6*R[0])%p
        if not l:return False
        z.append(l)
    vals=array('Q',(x*y%p for x,y in combinations_with_replacement(z,2)))
    nps=np.frombuffer(vals,dtype=np.uint64);nps.sort()
    if not np.all(nps[1:]!=nps[:-1]):return False
    print('r',r,'p',p,'t',t,'cube root',w,'degree cap',N,'vectors',len(z),'distinct products',len(vals),flush=True)
    return True
for r,cap in [(-1,1140),(432,6150),(-11664,18410)]:
    assert any(test(r,t,cap) for t in range(11,100))
