"""Unramified reduction bounds for the seven conjugate infinite differences."""
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sympy as sp
p=Path(__file__).resolve().parent
src=json.loads((p.parent/'length7-factors/factors.json').read_text())
x=sp.symbols('x')
@cache
def group_order(pr,res):
    row=next(z for z in src['data'] if (z['prime'],z['residue'])==(pr,res))
    f=sp.Poly.from_list(row['frobenius'],x,domain=sp.ZZ)
    e=next(m for m in range(1,7) if pow(pr,m,7)==1)
    assert gcd(7,pr-1)==1
    return e,abs(int(sp.resultant(f,x**e-1,x)))
def is_prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))
ans=[]
for case in src['ratios']:
    a,b=case['a'],case['b']
    orders={row['prime']:group_order(row['prime'],row['residue']) for row in src['data'] if b%row['prime']==a*row['residue']%row['prime']}
    g=gcd(*(n for e,n in orders.values()))
    fac={int(q):e for q,e in sp.factorint(g).items()}
    assert all(is_prime(q) for q in fac) and prod(q**e for q,e in fac.items())==g and 7 not in fac
    high=[q for q,e in fac.items() if e>=6]
    bound=None
    if high:
        assert (a,b,high)==(1,12,[2])
        raw=next(z['frobenius'] for z in src['data'] if (z['prime'],z['residue'])==(17,12))
        f=sp.Poly.from_list(raw,x,modulus=2)
        split=sp.Poly((x+1)**4*(x**4+x+1)*(x**4+x**3+1),x,modulus=2)
        assert f==split
        keep=sp.Poly((x+1)**4,x,modulus=2)
        other=f.exquo(keep)
        assert other.gcd(sp.Poly(x**6-1,x,modulus=2)).degree()==0
        bound=keep.degree();assert bound<6
    ans.append(dict(a=a,b=b,good_prime_extension_degree_and_order=orders,gcd_order=g,prime_factorization=fac,exceptional_two_rank_upper=bound))
print(json.dumps(dict(ratios=ans),indent=2))
