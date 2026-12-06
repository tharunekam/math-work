"""Certify the maximum number of named sections on a single positive integral chart."""
from itertools import combinations
from math import gcd, prod
from collections import Counter

from sympy import Poly, cancel, factorint, gcd as poly_gcd, resultant, symbols

t = symbols("t")
a = (t**2 + 2*t - 1) / (1+t**2)
c = (1 + 2*t - t**2) / (1+t**2)
u = cancel(a*c)
v = cancel((c**2-a**2)/2)
H = t**4-6*t**2+1
B = (1+t**2)**2
L = cancel(4*(4*u**2-1)/u)
A = cancel((4*u**2+1)**2/u**2)
scale = (H*B)**2
offset = 32*H*(4*H**2-B**2)*t*(1-t**2)
E = (4*H**2+B**2)**2-offset
F = (4*H**2+B**2)**2+offset
gap_factors = [t, t-1, t+1, t*t-3, 3*t*t-1, t*t-4*t+1,
               t*t-2*t-1, t*t+2*t-1, t*t+4*t+1]
assert abs(Poly((F-E).expand(),t).LC()) == abs(Poly(64*prod(gap_factors),t).LC())
assert Poly(F-E,t) in (Poly(64*prod(gap_factors),t), Poly(-64*prod(gap_factors),t))

def coefficients(f):
    return tuple(map(int, f.all_coeffs()))

def value(coeffs, x, modulus):
    y = 0
    for a in coeffs:
        y = (x*y+a) % modulus
    return y

def local_exponent(f,g,p):
    # Primitive projective pairs have a unit second coordinate, or else a unit
    # first coordinate and the other affine ratio is divisible by p.
    direct = (coefficients(f),coefficients(g))
    patches = [direct, tuple(a[::-1] for a in direct)]
    residues = [(0,0), (1,0)]
    modulus = 1
    for exponent in range(1,65):
        next_residues = []
        for patch,r in residues:
            for x in range(r,p*modulus,modulus):
                if patch and x % p:
                    continue
                if all(value(a,x,p*modulus)==0 for a in patches[patch]):
                    next_residues.append((patch,x))
        if not next_residues:
            return exponent-1
        modulus *= p
        residues = next_residues
    raise ArithmeticError("valuation unresolved")

def gcd_bound(f,g):
    res = int(resultant(f,g))
    assert res
    return prod(int(p)**local_exponent(f,g,int(p)) for p in factorint(abs(res)))


from fractions import Fraction
from pathlib import Path
import json
base=Path(__file__).resolve().parent
extras=json.loads((base/'affine-section-coordinates.json').read_text())
maps=[(1,0,0,1),(0,1,1,0),(1,1,-1,1),(-1,1,1,1)]
allsections=[Poly.from_list(v,t).as_expr() for v in json.loads((base/'regular-section-coordinates.json').read_text())]
for A,B,C,D in maps:
    scale=(A*A+C*C)**8
    for co in extras:
        n=sum(h*(A*t+B)**(18-i)*(C*t+D)**i for i,h in enumerate(co))
        allsections.append(cancel(n/(scale*(C*t+D)**2)))
assert len(set(map(str,allsections)))==19
def padded(f,d):return (0,)*(d-f.degree())+coefficients(f)
def gcd_hom(F,G):
    f=Poly.from_list(F,t);g=Poly.from_list(G,t)
    z=abs(int(resultant(f,g)))
    assert z
    for v in (f,g):z*=abs(int(v.LC()))
    ps=factorint(z)
    C=1
    for p in ps:
        p=int(p);live=[(0,0),(1,0)];q=1
        while live:
            nxt=[]
            for rev,x in live:
                for y in range(x,p*q,q):
                    if rev and y%p:continue
                    if all(value(h[::-1] if rev else h,y,p*q)==0 for h in (F,G)):nxt.append((rev,y))
            if not nxt:C*=q
            q*=p;live=nxt
    return C
def hom(f,m,n):return sum(x*m**(len(f)-1-j)*n**j for j,x in enumerate(f))
roots=[coefficients(Poly(r,t)) for r in (E,F)]
rows=[]
for i,Z in enumerate(allsections):
    n,d=map(lambda x:Poly(x,t),cancel(Z).as_numer_denom())
    k=max(d.degree(),n.degree()-16)
    U,V=padded(n,k+16),padded(d,k)
    if i>=11:
        cc=gcd_hom(U,V);g=max(gcd_hom(U,r) for r in roots)
        limit=1
        while 128*(limit+1)**(8-k)<g*cc*sum(map(abs,U)):limit+=1
        hits=[];checks=0
        for den in range(2,limit+1):
            for m in range(1,den):
                if gcd(m,den)!=1:continue
                p,q=sorted(hom(r,m,den) for r in roots)
                Z0=Fraction(hom(U,m,den),hom(V,m,den))
                if Z0<=2*q:continue
                N0,D0=Z0.numerator,Z0.denominator
                if q*(q-p)*D0**2>=gcd(N0,p)*N0:continue
                for first in range(2,(N0-1)//(q*D0)+1):
                    checks+=1
                    if all((first*(Z0-r)/(Z0-first*r)).denominator==1 for r in (p,q)):
                        hits.append((m,den,first))
        assert g==6400 and limit<=56 and not hits and not checks
        print('unshifted section',i,'verified through',limit,flush=True)
    for j,r in enumerate((0,E,F)):
        rest=[x for k,x in enumerate((0,E,F)) if k!=j]
        N,D=map(lambda x:Poly(x,t),cancel(r+(r-rest[0])*(r-rest[1])/(Z-r)).as_numer_denom())
        k=max(D.degree(),N.degree()-16)
        nu,de=padded(N,k+16),padded(D,k)
        bound=gcd_hom(nu,de)
        rows.append(dict(i=i,j=j,N=nu,D=de,C=str(bound)))

def bounds(coeffs,J,w):
    # Coefficients of J^d*f((w+s)/J), for s in [0,1].
    terms = [coeffs[0]]
    power = 1
    for a in coeffs[1:]:
        nxt = [0]*(len(terms)+1)
        for j,h in enumerate(terms):
            nxt[j] += w*h
            nxt[j+1] += h
        power *= J
        nxt[0] += a*power
        terms = nxt
    lo = terms[0]+sum(x for x in terms[1:] if x<0)
    hi = terms[0]+sum(x for x in terms[1:] if x>0)
    return max(0,lo,-hi), max(abs(lo),abs(hi))

gap_coeffs = [coefficients(Poly(f,t)) for f in gap_factors]

int_rows=[(r['N'],r['D'],int(r['C'])) for r in rows]
for n in range(2,256):
    for m in range(1,n):
        if gcd(m,n)>1:continue
        p,q=sorted(hom(b,m,n) for b in roots)
        for N,D,_ in int_rows[39:]:
            a,b=hom(N,m,n),hom(D,m,n)
            if b<0:a,b=-a,-b
            if not b or a<=2*q*b:continue
            g=gcd(a,b);a//=g;b//=g
            assert q*(q-p)*b*b>=gcd(a,p)*a

def active(w,J):
    radius=gap_coeffs
    lower=[bounds(f,J,w)[0] for f in radius]
    gaps=[(64*prod(v for k,v in enumerate(lower) if k!=j),0 if j<0 else len(radius[j])-1)
          for j in range(-1,len(lower))]
    accepted=[]
    q=(J*J+w*w)**8
    for i,(N,D,C) in enumerate(int_rows):
        hi=bounds(N,J,w)[1];lo=bounds(D,J,w)[0];k=len(D)-1
        if hi<2*q*lo:continue
        if any(g*lo*lo*J**(k+16)*256**(k-d)>=C*hi*J**(15-d+2*k) for g,d in gaps):
            continue
        accepted.append(i)
    return accepted
def extra_pairs(w,J):
    return [(i,j) for i,j in combinations(active(w,J),2) if j>=39 and i//3!=j//3]
refined=0
for w in range(512):
    if not extra_pairs(w,512):continue
    for sub in range(w*64,(w+1)*64):
        assert not extra_pairs(sub,32768)
        refined+=1
print("All 57 translates checked; additional cross-label intervals ruled out:",refined,flush=True)
