"""Residue-character pushforward at unramified rational primes, with residue degrees."""
from pathlib import Path
from collections import defaultdict,Counter
import json,runpy,io,contextlib
P=Path(__file__).resolve().parent
D=P.parents[1]/'search2/ratio2-steinberg-arithmetic'
with contextlib.redirect_stdout(io.StringIO()):v=runpy.run_path(str(D/'projected-transfer/verify_orbit.py'))
T,U,acts=v['T'],v['U'],v['acts']
def orbits(perm):
 left=set(range(len(perm)));out=[]
 while left:
  i=min(left);m=0
  while i in left:m|=1<<i;left.remove(i);i=perm[i]
  out.append(m)
 return tuple(sorted(out))
groups=defaultdict(set)
for a,m,_ in acts:groups[orbits(a)].add(orbits(m))
def R_transfer(src,dst,cor):
 rs=[]
 for om in dst:
  values=set()
  for j in range(len(cor)):
   if not om>>j&1:continue
   row=0
   for k,of in enumerate(src):
    n=om.bit_count()*(cor[j]&of).bit_count();d=of.bit_count()
    assert n%d==0
    row|=(n//d%2)<<k
   values.add(row)
  assert len(values)==1;rs.append(values.pop())
 return rs
def xorvec(v,rows):
 out=0
 while v:
  b=v&-v;v^=b;out^=rows[b.bit_length()-1]
 return out
def rankbasis(xs):
 ds={}
 for x in xs:
  while x and x.bit_length() in ds:x^=ds[x.bit_length()]
  if x:ds[x.bit_length()]=x
 return ds
def kernel(eqs,n):
 ds=rankbasis(eqs);free=[i for i in range(n) if i+1 not in ds];out=[]
 for j in free:
  z=1<<j
  for k,row in sorted(ds.items()):
   if (row&z).bit_count()%2:z|=1<<(k-1)
  assert not any((q&z).bit_count()%2 for q in eqs);out.append(z)
 return out
def evalrows(rs,x):return sum(((r&x).bit_count()%2)<<i for i,r in enumerate(rs))
div=defaultdict(dict)
for p,j,f,_ in map(json.loads,(D/'projected-units/divisor_rows.jsonl').read_text().splitlines()):div[p][j]=f
rows=[];failed=[];namb=0
for p,ms in map(json.loads,(P/'labels.jsonl').read_text().splitlines()):
 if not ms:failed.append(p);continue
 assert all(ms[j-1].bit_count()==f for j,f in div[p].items())
 choices=groups[tuple(sorted(ms))];assert choices,(p,ms)
 data=[]
 for target in choices:
  T0=R_transfer(ms,target,T);U0=R_transfer(target,ms,U)
  E=[xorvec(u,T0) for u in U0]
  assert all(xorvec(e,E)==e for e in E)
  eqs=[r^(1<<j) for j,r in enumerate(E)]
  known=[j-1 for j in div[p] if (p,j) not in [(4679,18),(4877,1)]]
  allx=kernel(eqs,len(ms));bound=kernel(eqs+[1<<j for j in known],len(ms))
  images=[evalrows(T0,z) for z in bound]
  assert all(evalrows(E,z)==z for z in allx)
  assert len(rankbasis(images))==len(bound)
  forced=[j for j in range(len(target)) if not any(y>>j&1 for y in images)]
  data.append(dict(frob_orbit_masks_45=list(target),forced_zero_target_orbits=forced,bound=len(bound),prior=len(allx),source_orbits=len(ms),forced_degrees=sorted(target[j].bit_count() for j in forced)))
 if len(data)>1:namb+=1
 # Any ambiguous generator gives the same fixed-orbit partition or report conservative bounds.
 dim=max(d['bound'] for d in data);prior=max(d['prior'] for d in data)
 rows.append(dict(p=p,certified_F_primes=len(known),prior=prior,dimension_upper=dim,ambiguous=len(data)>1,choices=data))
assert len(rows)+len(failed)==306
(P/'local_bounds.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
print(json.dumps(dict(labelled_primes=len(rows),unlabelled=failed,ambiguous=namb,local_dimension_strictly_reduced=sum(x['dimension_upper']<x['prior'] for x in rows),full_vanishing=[x['p'] for x in rows if x['dimension_upper']==0],entirely_zero_target_orbits=sum(min(len(v['forced_zero_target_orbits']) for v in row['choices']) for row in rows),examples=[dict(p=x['p'],before=x['prior'],after=x['dimension_upper']) for x in rows if x['dimension_upper']<x['prior']][:16],full_class_group_computed=False),indent=2))
