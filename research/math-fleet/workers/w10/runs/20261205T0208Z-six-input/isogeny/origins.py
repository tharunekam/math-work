"""Exact existence screens for rational split isogenous targets."""
from math import isqrt,prod
from pathlib import Path
import json
import sympy as S
here=Path(__file__).resolve().parent
r=json.loads((here/'../chebyshev/prior-models.json').read_text())['models'];x=S.symbols('x')
res=[]
for row in r:
    a,b,c=row['abc'];e=[-b*c,-a*c,-a*b]
    _,A,B,C=S.Poly(S.prod(x-q for q in e),x).all_coeffs()
    psi=3*x**4+4*A*x**3+6*B*x**2+12*C*x+4*A*C-B**2
    # Prove no rational 3-kernel by one small prime of nonexistence where possible.
    p=next((p for p in S.primerange(5,1500) if all((3*i**4+int(4*A)*i**3+int(6*B)*i*i+int(12*C)*i+int(4*A*C-B*B))%p for i in range(p))),None)
    if p is None:assert not S.polys.polytools.ground_roots(psi,x)
    ds=[prod(ev-v for v in e if v!=ev) for ev in e]
    assert all(d<0 or isqrt(d)**2!=d for d in ds)
    res.append(dict(abc=row['abc'],derivatives=ds,psi3_no_root_mod=p))
def sf(n):return prod(p for p,e in S.factorint(n).items() if e%2)
def test(typ,cls,mod):
    sq={i*i%mod for i in range(mod)}
    ok=[{q*i%mod for i in sq} for q in cls]
    z=[]
    for tt in range(mod):
        v=[tt+1,3*tt+1,4*tt+1] if typ=='max' else [tt+1,2*tt+1,12*tt*tt+19*tt+8]
        if all(x%mod in ss for x,ss in zip(v,ok)) and (33*tt*tt+46*tt+17)%mod in sq:z.append(tt)
    assert z==[]
    return dict(kernel=typ,squarefree=list(map(int,cls)),modulus=mod,survivor_residues=z)
cases=[test('max',[e*f,e,f],mod) for (e,f),mod in zip([(e,f) for e in [1,2] for f in [1,3]],[9,4,8,4])]
cases += [test('min',[d,e,sf(6*d*e)],mod) for (d,e),mod in zip([(d,e) for d in [1,2,3,6] for e in [1,3]],[9,4,4,8,8,4,4,64])]
print(json.dumps(dict(catalog=res,sadowski_integral_cases=cases),separators=(',',':')))
