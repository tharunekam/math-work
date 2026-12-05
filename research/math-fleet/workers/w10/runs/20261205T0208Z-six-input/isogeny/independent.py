"""Independently replay exact modular obstructions and all reported Vélu target coordinate equations."""
from fractions import Fraction as F
from pathlib import Path
from math import prod,isqrt
import json,hashlib
from gcd_cliques import compute
from transport import transport
p=Path(__file__).resolve().parent
r=json.loads((p/'origins.json').read_text());vcount=0
for row in r['catalog']:
    a,b,c=row['abc'];rr=[-a*b,-a*c,-b*c];pp=row['psi3_no_root_mod']
    for x in range(pp):
        # For Y²=f(X), the flex equation 2 f f''−f'²=0 is ψ3=0.
        y=prod(x-x0 for x0 in rr)
        dy=sum(prod(x-x0 for j,x0 in enumerate(rr) if j!=i) for i in range(3))
        ddy=2*sum(x-x0 for x0 in rr)
        assert (2*y*ddy-dy*dy)%pp
    assert all((d<0 or isqrt(d)**2!=d) for d in row['derivatives'])
    vcount+=1
for z in r['sadowski_integral_cases']:
    d,e,f=z['squarefree'];q=z['modulus']
    cand=set(range(q)); sq={h*h%q for h in range(q)}
    cond=(lambda i:[i+1,3*i+1,4*i+1]) if z['kernel']=='max' else (lambda i:[i+1,2*i+1,12*i*i+19*i+8])
    for i in list(cand):
        checks=zip(cond(i)+[33*i*i+46*i+17],[d,e,f,1])
        if any(not any((j*j*k-h)%q==0 for j in range(q)) for h,k in checks):cand.remove(i)
    assert not cand
rr=json.loads((p/'transport.json').read_text()); eligible=[]
for row in rr['results']:
    a,b,c=row['source']; C=a*b*c;e=row['kernel'];zs=[w-e for w in (-b*c,-a*c,-a*b) if w!=e];A=-sum(zs);B=prod(zs)
    for x,u,v in row['source_image']:
        X=F(C*x-e);y=isqrt(prod(1+k*x for k in (a,b,c)))*C
        assert F(u)==(X*X+A*X+B)/X and F(v)==y*(X*X-B)/(X*X)
        assert F(v)**2==prod(F(u)-r for r in row['roots'])
    if sum(row['pair_edges'])>0:
        zz=transport(a,b,c,{z[0] for z in row['source_image'] if z[0]},e,isqrt(B),A,minimum=2)
        eligible.append(dict(source=row['source'],target_pair_models=zz['hits']))
control=compute((1,5,26),{F(n) for n in [1,4,24,97,17480760]},minimum=5)
assert any(z['coeffs']==(1,5,26) for chart in control['charts'] for z in chart['found'])
print(json.dumps(dict(catalog_verified=vcount,Sadowski_classes=len(r['sadowski_integral_cases']),source_quotients_verified=len(rr['results']),
        total_quotient_coordinates=sum(z['pool_points'] for z in rr['results']),all_eligible_pairs=eligible,
        normalizer_recovered_five_control=True),indent=2))
