"""Unit propagation with deletion-free derivations on only the original 278-cell red and blue AP rows."""
from pathlib import Path
from itertools import product
from collections import defaultdict,deque
import json,time
D=Path(__file__).resolve().parent
N=278;clauses=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,139) for a in range(N-2*d)]
nred=len(clauses);clauses += [[a+d*t+1 for t in range(17)] for d in range(1,18) for a in range(N-16*d)]
occ=defaultdict(list)
for i,c in enumerate(clauses):
 for l in c:occ[l].append(i)
def propagate(assigned,extra=()):
 val=assigned.copy();work=deque(extra or list(val));hints=[]
 for l in extra:
  if -l in val:return val,[],True
  val.add(l)
 while work:
  p=work.popleft()
  for idx in occ[-p]:
   c=clauses[idx];u=0
   for l in c:
    if l in val:break
    if -l not in val:
     if u:break
     u=l
   else:
    if not u:return val,hints+[(idx+1,0)],True
    val.add(u);work.append(u);hints.append((idx+1,u))
 return val,hints,False
def fixed(s,t):
 return {(s+2*i+1)*(1 if i in (t,t+17,t+22,t+39) else -1) for i in range(69)}
def solve(f,other=None):
 raw=set(f)
 if other: raw|=other
 v,hs,conf=propagate(raw)
 if conf:return {'initial':hs,'kind':'unit','tested':0}
 tries=0;forced=[]
 while True:
  changed=False
  for k in range(1,279):
   if k in v or -k in v:continue
   tries+=1
   l,lh,lc=propagate(v,[k]);r,rh,rc=propagate(v,[-k])
   if lc and rc:return {'kind':'failed','initial':hs,'forced':forced,'pivot':k,'left':lh,'right':rh,'tested':tries}
   if lc or rc:
    taken=-k if lc else k
    forced.append({'literal':taken,'refute':lh if lc else rh,'propagate':rh if lc else lh})
    v=r if lc else l;changed=True;break
  if not changed:break
 return {'kind':'open','initial':hs,'forced':forced,'tested':tries,'remaining':278-len(v)}
data={};t0=time.monotonic()
for s in [0,1,138,139]:
 for t in range(13,17):
  r=solve(fixed(s,t));data[f'{s}_{t}']=r;print(s,t,r['kind'],r['tested'],len(r.get('forced',[])),flush=True)
(D/'single-four69.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
diags={}
for a,b in [(0,139),(1,138)]:
 for t,u in product(range(13,17),repeat=2):
  r=solve(fixed(a,t),fixed(b,u));assert r['kind']=='unit';diags[f'{a}_{t}_{b}_{u}']=r
(D/'diagonal-four69.json').write_text(json.dumps(diags,separators=(',',':'))+'\n')
print('seconds',round(time.monotonic()-t0,3))
