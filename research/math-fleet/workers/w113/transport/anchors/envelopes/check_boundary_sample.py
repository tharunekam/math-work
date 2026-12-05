"""Check the exact 4/105 boundary at original limiting anchor 1694, including clipping."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import re
import sys

anchors, cert, out, lean = map(Path,sys.argv[1:])
raw=anchors.read_bytes(); assert hashlib.sha256(raw).hexdigest()=='4f81c39f2c30103de6e2768cb8c9bf1824f0d255f487148c93b5ff18cbb0a4f7'
cases=re.findall(r'⟨(\d+), #\[([\d, ]+)\], #\[[\d, ]+\]⟩',raw.decode()); d,w=cases[1694];d=int(d);w=list(map(int,w.split(',')))
m,p,n,k=map(int,cert.read_text().splitlines()[1695].split());u=[c*k if m>>i&1 else 0 for i,c in enumerate(w)]
if p<13:u[p]=n
assert k==1 and d==210 and sum(u)==109
v=w[:];v[1]-=4;v[0]+=4
t=[min(x,y) for x,y in zip(u,v)];rad=sum(abs(x-y) for x,y in zip(w,v))
cost=re.search(r'^def orderedCost.*? := 2 \* \((.+)\)$',raw.decode(),re.M)[1]
edges=[tuple(map(int,p)) for p in re.findall(r'coord x (\d+) \* coord x (\d+)',cost)]
q=lambda x:2*sum(x[i]*x[j] for i,j in edges)
assert sum(v)==sum(w)==d and F(rad,d)==F(4,105) and 2*sum(t)==d and q(t)<=q(u) and 25*q(u)==d*d
facts=[' + '.join(map(str,w))+' = 210',' + '.join(map(str,v))+' = 210',' + '.join(map(str,u))+' = 109',
       '105 * ('+' + '.join(map(str,[abs(a-b) for a,b in zip(w,v)]))+') = 4*210',
       '2 * ('+' + '.join(f'min {a} {b}' for a,b in zip(u,v))+') = 210',
       '25 * (2 * ('+' + '.join(f'{u[i]}*{u[j]}' for i,j in edges)+')) = 210^2',
       '25 * (2 * ('+' + '.join(f'{t[i]}*{t[j]}' for i,j in edges)+')) ≤ 210^2']
lean.write_text('prelude\nimport Init.Data.Nat.Basic\nnamespace W113EnvelopeBoundary\n'+
               '\n'.join(f'theorem verified{i} : {f} := by decide' for i,f in enumerate(facts))+
               '\n#print axioms verified6\nend W113EnvelopeBoundary\n')
out.write_text(json.dumps(dict(original_row=1694,center=w,envelope=u,endpoint_capacity=v,clipped_witness=t,denominator=d,
                              radius=str(F(rad,d)),mass=str(F(sum(t),d)),energy=str(F(q(t),d*d)),
                              envelope_mass=str(F(sum(u),d)),envelope_energy=str(F(q(u),d*d)),
                              shape='closed 4/105 boundary with clipped mass exactly one half'),indent=2)+'\n')
