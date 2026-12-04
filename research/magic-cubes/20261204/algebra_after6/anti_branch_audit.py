"""Reconstruct every GF(p) anti-Cartier certificate for binary branch quadratics of height 80."""
from math import gcd
from pathlib import Path
import itertools
import numpy as np
from sympy.polys.domains import GF
from sympy.polys.fields import field

ROOT=Path(__file__).resolve().parent.parent/'highrank_after6'/'rowpair_residues'

def axisf(p):
    K,s=field('s',GF(p));U=s;L=K.one
    for _ in range(2):
        den=(U+L)**3
        U,L=L*(2*U-L)**3/den,U*(2*L-U)**3/den
    D=L-1;F=D.numer.ring.one
    for v,sgn in ((D.numer,1),(D.denom,-1)):
        for g,e in v.sqf_list()[1]:F*=g**(sgn*e%3)
    F*=D.numer.LC/D.denom.LC
    while not F.get((0,),0):F=F.exquo(s.numer)
    assert F.degree()==14 and F.gcd(F.diff(0)).degree()==0
    f=np.zeros(43,dtype=np.int64)
    f[::3]=np.array([int(z) for z in reversed(F.to_dense())])
    assert np.array_equal(f,f[::-1]) or np.array_equal(f,(-f[::-1])%p)
    return f

def left_null(M,p):
    A=M.copy()%p;n=len(M);r=0
    for j in range(n):
        k=next((k for k in range(r,n) if A[k,j]),None)
        if k is None:continue
        A[[r,k]]=A[[k,r]]
        z=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*z)%p
        r+=1
    return n-r

def power(f,k,p):
    c=np.array([1],dtype=np.int64)
    while k:
        if k%2:c=np.convolve(c,f)%p
        k//=2
        if k:f=np.convolve(f,f)%p
    return c

def checkrows(p):
    f=axisf(p);F=GF(p)
    from sympy.polys.rings import ring
    P,x=ring('x',F);fp=sum(int(c)*x**i for i,c in enumerate(f))
    target=1+sum((y*y-x0**3+432)%p==0 for x0 in range(p) for y in range(p));a=p+1-target
    assert a%p
    records=[tuple(map(int,line.split())) for line in (ROOT/f'p{p}.tsv').read_text().splitlines()]
    fpower=[power(f,k*(p-1)//3,p) for k in (1,2)]
    orbit_table={};w=next(t for t in range(2,p) if pow(t,3,p)==1)
    for A,B,C,*expected in records:
        h=P(A)*x*x+P(B)*x+P(C)
        if (B*B-4*A*C)%p==0 or h.degree()<1 or h.gcd(fp).degree()>0:
            actual=[-1,-1,-1,-1]
        else:
            H=power(np.array([C,B,A],dtype=np.int64),(p-1)//2,p)
            actual=[]
            for k in (1,2):
                prod=np.convolve(H,fpower[k-1])%p
                m=14*k;j=np.arange(m)
                e=p*(j[None,:]+1)-1-j[:,None]
                ok=(e>=0)&(e<len(prod));M=np.zeros((m,m),dtype=np.int64);M[ok]=prod[e[ok]]
                for shift in (a,-a):actual.append(left_null(M-shift*np.eye(m,dtype=np.int64),p))
        assert actual==expected,(p,A,B,C,actual,expected)
        for aa,cc in [(A,C),(C,A)]:
            for t in [1,w,w*w%p]:
                v=[aa*t*t%p,B*t%p,cc%p]
                inv=pow(next(x for x in v if x),-1,p)
                key=tuple(x*inv%p for x in v)
                typ=any(actual)
                if key in orbit_table:assert orbit_table[key]==typ
                orbit_table[key]=typ
    return orbit_table,len(records)

def main():
    h=80;r=range(-h,h+1)
    V=np.array([(a,b,c) for a,b,c in itertools.product(range(h+1),r,r) if not (a==0 and b<=0) and gcd(a,gcd(b,c))==1 and b*b!=4*a*c],dtype=np.int16)
    print('initial',len(V),flush=True);assert len(V)==1732817
    nr=0
    for p in [13,19,31,37,43,61,67,73,79,97,103]:
        d,n=checkrows(p);nr+=n;inv=np.array([0]+[pow(q,-1,p) for q in range(1,p)],dtype=np.int32)
        M=np.zeros(p*p+p+1,dtype=np.int8)-1
        for (a,b,c),q in d.items():M[b*p+c if a else (p*p+c if b else p*p+p)]=q
        A,B,C=(V.astype(np.int32)%p).T
        I=np.where(A,inv[A],np.where(B,inv[B],inv[C]))
        ids=np.where(A,(B*I%p)*p+C*I%p,np.where(B,p*p+C*I%p,p*p+p))
        assert np.all(M[ids]>=0)
        V=V[M[ids]>0]
        print('p',p,'audited orbit matrices',n,'remaining branch quadratics',len(V),flush=True)
    assert nr==2654 and len(V)==0
    print('all',nr,'orbit records including collision markers verified',flush=True)

if __name__=='__main__':main()
