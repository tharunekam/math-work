"""Prove all powers of a good Frobenius have degree twelve using a modular determinant."""
from math import lcm
from pathlib import Path
import json
import sympy as sp
p=Path(__file__).resolve().parent
factors=json.loads((p/'factors.json').read_text())
D=132; bound=2*D*D
phi=list(range(bound+1))
for m in range(2,bound+1):
    if phi[m]!=m: continue
    for j in range(m,bound+1,m):phi[j]-=phi[j]//m
M=lcm(*(m for m in range(1,bound+1) if phi[m]<=D))
x=sp.symbols('x')
def prime_cert(row):
    coef=row['frobenius']
    pol=sp.Poly.from_list(coef,x,domain=sp.ZZ)
    if not pol.is_irreducible:return None
    for l in list(sp.primerange(100003,100700)):
        f=sp.Poly.from_list(coef,x,modulus=l)
        if f.gcd(f.diff()).degree()>0:continue
        g=sp.Poly(1,x,modulus=l)
        base=sp.Poly(x,x,modulus=l)
        n=M
        while n:
            if n&1:g=(g*base).rem(f)
            base=(base*base).rem(f)
            n//=2
        v=sp.Poly(1,x,modulus=l)
        cols=[]
        for i in range(12):
            cols.append([int(v.nth(j))%l for j in range(12)])
            v=(v*g).rem(f)
        det=int(sp.Matrix(cols).det(method='domain-ge')%l)
        if det:return dict(prime=row['prime'],residue=row['residue'],witness=l,determinant=det)
    return None
records={}
ans=[]
for ar in factors['ratios']:
    a=ar['a'];b=ar['b'];choice=None
    for row in factors['data']:
        k=(row['prime'],row['residue'])
        if b%k[0]!=a*k[1]%k[0] or row['factor_degrees']!=[[12,1]]:continue
        if k not in records:records[k]=prime_cert(row)
        if records[k]:choice=records[k];break
    assert choice
    ans.append(dict(a=a,b=b,**choice))
print(json.dumps(dict(degree_bound=D,euler_phi_search_limit=bound,multiple=M,ratios=ans),indent=2))
