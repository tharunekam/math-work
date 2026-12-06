"""Classify E(Q[t]) on the split progression model."""
import json
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
from runpy import run_path

root_dir = Path(__file__).resolve().parent
previous = run_path(str(root_dir / 'verify-regular-sections.py'))
P,E,F = (previous[k] for k in ('P','E','F'))
poly,add,G,Pd,Td,bad = (previous[k] for k in ('poly','add','G','Pd','Td','bad'))
from sympy import Matrix, Rational, cancel
from sympy.polys.fields import field
from sympy import QQ
from fractions import Fraction
K,s=field('s',QQ)
def at_infty(f,h):
    return sum(K(int(poly(f).nth(i)))*s**(h-i) for i in range(h+1))
e,f=at_infty(E,16),at_infty(F,16)
def addK(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if y+w==0:return None
        slope=(3*x*x-2*(e+f)*x+e*f)/(2*y)
    else:slope=(w-y)/(z-x)
    X=slope*slope+e+f-x-z
    return X,slope*(x-X)-y
def neg(P):return P[0],-P[1]
base=[0,1,2,3,5]
b=[(at_infty(P[i][0],16),at_infty(P[i][1],24)) for i in base]
B=[addK(q,q) for q in b]
A1=addK(B[0],neg(B[2]))
A2=addK(B[4],neg(B[2]))
A3=addK(addK(B[1],B[1]),addK(B[2],B[3]))
def coeffs(x,h):
    g,d=x.numer,x.denom
    nz=min(i[0] for i,c in d.items())
    num={i[0]-nz:Fraction(int(c.numerator),int(c.denominator)) for i,c in g.items()}
    den={i[0]-nz:Fraction(int(c.numerator),int(c.denominator)) for i,c in d.items()}
    assert min(num,default=0)>=0
    out=[]
    for j in range(h+1):
        v=num.get(j,0)-sum(out[j-i]*den.get(i,0) for i in range(1,j+1))
        out.append(v/den[0])
    return out

from fractions import Fraction
expected = list(map(Fraction,['9/4','4','9/4','1/36','9/4']))
torus = []
for X,Y in B:
    x0,y0=coeffs(X,0)[0],coeffs(Y,0)[0]
    assert x0!=25 and y0*y0==x0*(x0-25)**2
    tau=y0/(x0-25)
    torus.append((tau-5)/(tau+5))
assert torus==expected
logs=[]
a20=coeffs(-e-f,0)[0]
for T in (A1,A2,A3):
    z=coeffs(-T[0]/T[1],3)
    assert z[0]==0
    logs.append([z[1],z[2],z[3]+a20*z[1]**3/3])
det=Matrix(logs).det()
assert det==Rational(1097136,15625)
print("formal logarithm determinant",det,flush=True)

assert all(88*G.inv()[j,j]<4 for j in range(4))
assert 88*G.inv()[4,4]<9
extra_words=[]
for v in product(range(-1,2),range(-1,2),range(-1,2),range(-1,2),range(-2,3)):
    if next((x for x in v if x),0)<=0:continue
    norm=(Matrix([v])*G*Matrix(v))[0]
    if norm>88:continue
    W=v[0]+v[2]+v[4]
    if v[3]!=W or v[1]!=2*W:continue
    for j,mask in enumerate(Td):
        for value,flag in zip(v,Pd):
            if value%2:mask^=flag
        branch_sum=sum(degree for k,(_,_,_,degree) in enumerate(bad) if mask>>k&1)
        height=norm/4+Rational(branch_sum,2)
        if 16<height<=22:extra_words.append((v,j,height))
assert extra_words==[((0,0,1,0,-1),0,18),((1,0,-1,0,0),0,18)]

new_forms=[]
counts=[]
for i,j in ((2,5),(0,2)):
    x,y=P[j]
    X,Y=add(P[i],(x,-y))
    num,den=cancel(X).as_numer_denom()
    assert den==1
    N=poly(num)
    assert N.degree()==18
    new_forms.append(list(map(int,N.all_coeffs())))
    C=max(previous['gcdnum'](N,poly(r)) for r in (E,F))
    size=sum(map(abs,new_forms[-1]))
    assert C==6400 and size==89888 and 128*7**8>C*size
    first_factors=0
    for n in range(2,7):
        for m in range(1,n):
            if gcd(m,n)!=1:continue
            p,q=sorted(previous['hom'](poly(r),m,n) for r in (E,F))
            Z=Fraction(sum(x*m**(18-k)*n**k for k,x in enumerate(new_forms[-1])),n*n)
            k=2
            while k*q<Z:
                first_factors+=1
                assert any((k*(Z-r)/(Z-k*r)).denominator>1 for r in (p,q))
                k+=1
    counts.append(first_factors)
assert counts==[0,1]
assert new_forms==json.loads((root_dir/'affine-section-coordinates.json').read_text())
print("thirteen affine non-torsion abscissas, no positive integral chart",flush=True)
