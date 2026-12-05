"""Verify the entire two-sided set of units for the marked source squareclass."""
from pathlib import Path
from itertools import combinations
from math import prod,isqrt
import json
from indexed_norm import indexed_records
from verify_orbit_sieve import replay
from replay_exponents import verify
from stream_unit import stream_unit
root=Path(__file__).resolve().parent
t=100831;cl=1;abc=[1,12*t+7,12*t*t+19*t+8]
r=json.loads((root/f'orbit-source-{t}-{cl}.json').read_bytes())
assert abc==r['abc']
ds=r['squarefree']
parts=next(row['classes'] for row in json.loads((root/'integral-classes.json').read_bytes()) if row['t']==t)
assert parts[cl]['squarefree']==ds
survivors=replay(r,allow_survivors=True,solver=indexed_records)
a,b=abc[:2];h=2*a*b;g=a+b;k=b-a;D=r['D']
x=403325;u=h*x+g;v=isqrt((u*u-k*k)//D)
assert sorted(survivors)==[(u,-v),(u,v)]
roots=[p*q for p,q in combinations(abc,2)];B=sum(roots);C=sum(p*q for p,q in combinations(roots,2))
disc=9**6*prod((p-q)**2 for p,q in combinations(roots,2));shortA=81*C-27*B*B
ell=lambda z:3*len(str(z))
c1=11*(isqrt(disc)+1)*(8+ell(disc))**4;c2=10**4*max(16*shortA**2,256*disc)
HH=5*10**64*c1*ell(c1)*(c1+ell(c2))
assert HH<10**186 and 2*(h+g)<10**24
E,F,pd=stream_unit(D,r['period'])
cert=json.loads((root/f'exponent-source-{t}-{cl}-positive.json').read_bytes())
mod,z=verify(cert,abc,ds,(D,E,F,a,b),(u,v))
assert z==[0] and 10**201<mod and HH+1000<10**201
factors=[1+q*x for q in abc];y=isqrt(prod(factors))
assert all(xi%di==0 and isqrt(xi//di)**2==xi//di for xi,di in zip(factors,ds,strict=True)) and y*y==prod(factors)
out=dict(t=t,class_id=cl,abc=abc,squarefree=ds,representatives=r['seeds'],surviving_indices=r['surviving'],surviving_seeds=survivors,height_bound=HH,exponent_abs_less_than=10**201,final_modulus=mod,residues=z,point=[x,y])
(root/'class-100831-1-complete.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print('COMPLETE',out,flush=True)
