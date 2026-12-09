import json
from pathlib import Path
import sympy as sp
d,H=sp.symbols('d H')
basis=[d**(i-j)*H**j for i in range(5) for j in range(i+1)]
def form(v):return sum(k*m for k,m in zip(v,basis))
src=json.loads(Path('q7-parallel.json').read_text());origin=[1,4,H+4-4*d,H+1-2*d,H,H+1+2*d,H+4+4*d];W=H-d*d
out={}
for row in src['support']:
 for f,m in sp.factor_list(form(row['eq']))[1]:
  pp=sp.groebner([f],d,H,order='lex',domain=sp.QQ)
  def rem(v):return pp.reduce(sp.sympify(v))[1]
  if not rem(W) or len(set(map(rem,origin)))<7 or 0 in set(map(rem,origin)):continue
  key=str(f)
  if key not in out:out[key]={'raw':0,'sites':{},'universal':[]}
  z=out[key]
  for r in row['records']:
   z['raw']+=1
   X,T=map(form,[r['P'],r['T']])
   if rem(T)==0 or rem(T-8*W)==0:continue
   E=rem(form(r['fresh'])) if r['fresh'] is not None else None
   if E is not None and (not E or E in map(lambda x:rem(2*x),origin)):continue
   site=str(rem(X))+'|'+str(rem(T))
   if E is None:z['universal'].append(site)
   else:z['sites'].setdefault(str(E),[]).append(site)
for f,z in out.items():
 un=set(z['universal']);z['cap']=max([len(un)]+[len(un|set(v)) for v in z['sites'].values()])
Path('q7-parallel-components.json').write_text(json.dumps(out,separators=(',',':')))
print(len(out),max(z['cap'] for z in out.values()),[(f,z['cap']) for f,z in out.items() if z['cap']>=8],flush=True)
