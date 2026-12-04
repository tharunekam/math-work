"""Search smooth reductions whose minus Hasse–Witt characteristic polynomial is irreducible."""
from pathlib import Path
from math import gcd, lcm
from functools import cache
import json
import sympy as sp
pdir=Path(__file__).resolve().parent
x,y=sp.symbols('x y');F=x**7-14*x**5+49*x**3-36*x;T=sp.resultant(F-y,sp.diff(F,x),x)
@cache
def tables(p):
    data=[[1]]
    for k in range(1,p):
        old=data[-1];new=[0]*(len(old)+7)
        for i,c in enumerate(old):
            if c:
                for j,v in [(1,-36),(3,49),(5,-14),(7,1)]:new[i+j]+=c*v
        data.append([c%p for c in new])
    def get(i,j):return data[i][j] if 0<=j<len(data[i]) else 0
    def build(indices):
        forms=[]
        for (i,j) in indices:
            row=[]
            for (k,l) in indices:
                I=p*i-k;J=p*j-l
                row.append([get(h,I)*get(p-1-h,J)%p for h in range(p)])
            forms.append(row)
        return forms
    return [build([(i,j) for i in range(1,7) for j in range(1,7-i) if (i+j)%2==e]) for e in [0,1]]
def hwp(form,p,r):
    powers=[pow(r,h,p) for h in range(p)]
    M=sp.Matrix([[sum(v*w for v,w in zip(exps,powers))%p for exps in row] for row in form])
    return sp.Poly.from_list([int(c)%p for c in M.charpoly().all_coeffs()],x,modulus=p)
# Distinct ordered pairs of roots of an ordinary dimension-nine characteristic polynomial.
D=18*17
phi=list(range(2*D*D+1))
for m in range(2,len(phi)):
    if phi[m]==m:
        for j in range(m,len(phi),m):phi[j]-=phi[j]//m
M=lcm(*(m for m in range(1,len(phi)) if phi[m]<=D))

def isolated(P,p):
    # In irreducible degree nine, z^M generates the full residue field
    # iff its degree does not divide three (all proper divisors of nine do).
    base=sp.Poly(x,x,modulus=p)
    z=sp.Poly(1,x,modulus=p)
    m=(M*(p**3-1))%(p**9-1)
    while m:
        if m&1:z=(z*base).rem(P)
        base=(base*base).rem(P)
        m//=2
    return [int(c)%p for c in z.all_coeffs()] if z!=sp.Poly(1,x,modulus=p) else None

@cache
def witness(p,r):
    if sp.gcd(sp.Poly(T,y,modulus=p),sp.Poly(T.subs(y,r*y),y,modulus=p)).degree()>0:return None
    P=hwp(tables(p)[0],p,r)
    if P.nth(0)==0 or not P.is_irreducible:return None
    cert=isolated(P,p)
    if cert is None:return None
    return [int(k)%p for k in P.all_coeffs()],cert
ref=json.loads((pdir.parent/'length7-factors/factors.json').read_text())
# Check the entire invariant block against all separately counted good Frobenius polynomials.
nplus=0
for row in ref['data']:
    p,r=row['prime'],row['residue']
    fromcounts=sp.Poly.from_list(row['frobenius'],x,modulus=p)
    assert fromcounts==sp.Poly(x**6,x,modulus=p)*hwp(tables(p)[1],p,r)
    nplus+=1
rows=[]
for e in ref['ratios']:
    a,b=e['a'],e['b']
    for p in sp.primerange(11,1000):
        r=b*pow(a,-1,p)%p
        c=witness(p,r)
        if c:
            rows.append(dict(a=a,b=b,p=p,r=r,minus_charpoly=c[0],power_witness=c[1]));break
    else:raise ArithmeticError((a,b))
print(json.dumps(dict(plus_block_checks=nplus,root_ratio_degree_bound=D,exponent=M,witnesses=rows),indent=2))
