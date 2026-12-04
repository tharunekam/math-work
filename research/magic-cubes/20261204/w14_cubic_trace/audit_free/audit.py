"""Independent algebraic, Sturm, irreducibility and Frobenius checks."""
import json
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path
import sympy as sp

x,w,z=sp.symbols('x w z')
D=1-x**3
N=3*x*(1-x**3+x**6)
H=1-6*x**3+3*x**6+x**9
K=1+3*x**3-6*x**6+x**9
F=(N*w)**3-3*N*K**2*w**2+3*D*N**2*K*w+H**3*z-D*K**3
assert sp.Poly(F,x).degree()==30 and sp.Poly(F,x).LC()==1
assert F.subs({x:1,w:1,z:2})==16
# The tangent at (x,1) gives the third point (negative of twice the point).
two=sp.Matrix([2*x**3-1,x*(2-x**3),1+x**3])
old=sp.Matrix([x,1,1]); chord=old.cross(two)
assert sp.expand(chord.dot(sp.Matrix([H,K,N])))==0
assert sp.expand(K**3-H**3-D*N**3)==0
assert sp.expand(two[1]**3-two[0]**3-D*two[2]**3)==0
assert sp.expand(old.cross(sp.Matrix([-two[1],-two[0],two[2]])).dot(sp.Matrix([1,x**2,0])))==0
r,s,q,g=sp.symbols('r s q g')
# Direct symmetric reduction of the claimed Vieta relation in the OTHER two roots:
# for slope m, any third root q obeys q^3-(m*q+b)^3=g.
m,b=sp.symbols('m b')
den=1-m**3
total=3*m**2*b/den
pairs=-3*m*b**2/den
prod=pairs-q*(total-q)
sumc=(total-q)**3-3*prod*(total-q)
gv=q**3-(m*q+b)**3
assert sp.cancel(prod**3-3*q*q*prod**2+3*gv*q*prod+(q**3-gv)*sumc-gv*q**3)==0

def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def primitive(a):
    trim(a)
    if not a:return []
    d=reduce(gcd,a,0)
    return [c//d for c in a]
def rem_int(a,b):
    a=a[:]
    while len(a)>=len(b):
        d=len(a)-len(b);k=a[-1]*(1 if b[-1]>0 else -1)
        a=[c*abs(b[-1]) for c in a]
        for j,c in enumerate(b):a[d+j]-=k*c
        a=primitive(a)
    return a
def sturm(a):
    seq=[a,b:=[i*c for i,c in enumerate(a)][1:]]
    while (r:=rem_int(seq[-2],seq[-1])):seq.append([-c for c in r])
    return seq
def sg(n):return (n>0)-(n<0)
def sign(a,y):
    if y=='+':return sg(a[-1])
    if y=='-':return sg(a[-1])*(-1)**(len(a)-1)
    y=Fraction(y); v=0
    for i,c in enumerate(a):v+=c*y.numerator**i*y.denominator**(len(a)-1-i)
    return sg(v)
def variation(seq,y):
    signs=[s for a in seq if (s:=sign(a,y))]
    return sum(a!=b for a,b in zip(signs,signs[1:]))
def remainder(a,b,p):
    while len(a)>=len(b):
        d=len(a)-len(b);k=a[-1]*pow(b[-1],-1,p)%p
        for j,c in enumerate(b):a[d+j]=(a[d+j]-k*c)%p
        trim(a)
    return a
def pgcd(a,b,p):
    while b:a,b=b,remainder(a,b[:],p)
    return a
def mul(a,b,f,p):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]=(c[i+j]+v*w)%p
    return remainder(trim(c),f,p)
def power(a,p,f):
    n=p;r=[1]
    while n:
        if n%2:r=mul(r,a,f,p)
        n//=2;a=mul(a,a,f,p)
    return r
def factor_degrees(poly,p):
    f=trim([c%p for c in poly]);assert len(f)==31
    assert len(pgcd(f[:],trim([i*c%p for i,c in enumerate(f)][1:]),p))==1
    h=[0,1];ds=[];found=0
    for i in range(1,31):
        h=power(h,p,f);hminus=h[:]+[0]*max(0,2-len(h));hminus[1]=(hminus[1]-1)%p
        d=len(pgcd(f[:],trim(hminus),p))-1
        d-=sum(j for j in ds if not i%j);assert d>=0 and d%i==0
        ds.extend([i]*(d//i));found+=d
        if found==30:break
    assert found==30
    return ds
def dense(expr):
    poly=sp.Poly(expr,x).clear_denoms(convert=True)[1].primitive()[1]
    return [int(c) for c in reversed(poly.all_coeffs())]
if __name__=='__main__':
    here=Path(__file__).parent
    vectors=[list(reversed(json.loads(r))) for r in (here/'critical_vectors.jsonl').read_text().splitlines()]
    assert len(vectors)==2
    for t,f in enumerate(vectors):
        lo,hi,end=(1,Fraction(25,24),Fraction(25,24)) if t==0 else (Fraction(48,49),1,Fraction(48,49))
        seq=sturm(f);assert sign(f,lo) and sign(f,hi)
        vl,vh=variation(seq,lo),variation(seq,hi);assert vl==vh
        g=dense(F.subs({z:8*w**3-6*w**2 if t==0 else 8-6*w}).subs(w,end));ss=sturm(g)
        va,vb=variation(ss,'-'),variation(ss,'+');assert va==vb
        print('boundary',t+1,'critical polynomial degree',len(f)-1,'interval',lo,hi,'endpoint signs',sign(f,lo),sign(f,hi),'Sturm variations',vl,vh,'boundary real-polynomial variations',va,vb)
        for k,p,q in zip(range(2,7),([127,79,17],[17,769,23,281,67])[t],([37,43,19],[37,67,41,67,73])[t]):
            W=Fraction(k*k,k*k-1)
            if t:W=1/W
            f=dense(F.subs({w:W,z:8-6*W if t else 8*W**3-6*W**2}))
            d=factor_degrees(f,p);e=factor_degrees(f,q)
            assert d==[30] and any(v in (17,19,23,29) for v in e)
            print('K',k,'irreducible at',p,'long prime cycle at',q,e)
