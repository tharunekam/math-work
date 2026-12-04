"""Determine all locally forced LCM primes beyond the automatic 2,3,5,7."""
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sympy as s
from local import F

T=s.Symbol('T')
f=prod(T-j for j in range(-3,4)).expand()
D=823543*T**3-8131898880*T**2+5276639821824*T-619173642240000
U=s.Symbol('U')
assert s.resultant(s.diff(f,T),f-U,T)==D.subs(T,U**2)
def df(x):return 7*x**6-70*x**4+147*x*x-36
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
primes=[p for p in range(2,1101) if prime(p)]
small={}
for p in primes:
    values={F(x)%p for x in range(p)}-{0}
    smooth={F(x)%p for x in range(p) if df(x)%p}-{0}
    small[p]=values,smooth
witnesses=json.loads(Path('bad_unit_witnesses.json').read_text())
rows=json.loads(Path('local.json').read_text())['rows']
out=[]
for row in rows:
    a,b=row['a'],row['b']
    scaled=s.Poly(a**6*D.subs(T,s.Rational(b*b,a*a)*T),T).as_expr()
    R=abs(int(s.resultant(D,scaled,T)))
    assert R
    rem=R
    for p in primes:
        while rem%p==0:rem//=p
    key=f'{b}/{a}'
    large=witnesses[key]
    assert prod(M**k for M,k,x,y in large)==rem
    for M,k,x,y in large:
        assert M>1100 and k>0
        assert gcd(F(x)*F(y)*df(x),M)==1 and (a*F(y)-b*F(x))%M==0
    forced=[]
    for p in primes:
        if p<=7:continue
        values,smooth=small[p]
        all_x={b*v%p for v in values};all_y={a*v%p for v in values}
        if not all_x&all_y:forced.append(p);continue
        assert all_x&{a*v%p for v in smooth} or all_y&{b*v%p for v in smooth}
    out.append({'ratio':key,'exact_additional_locally_forced_primes':forced,
                'critical_resultant_abs':R,'large_bad_factors_with_smooth_unit_witness':len(large)})
print(json.dumps({'largest_directly_tested_prime':primes[-1],'large_prime_cutoff':1100,
                  'total_large_bad_factor_witnesses':sum(len(v) for v in witnesses.values()),
                  'rows':out},indent=2))
