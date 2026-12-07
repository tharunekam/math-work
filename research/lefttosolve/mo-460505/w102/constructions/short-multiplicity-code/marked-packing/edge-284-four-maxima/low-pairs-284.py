"""Screen every classified K section against the twelve forced high-free pair lines."""
import json,itertools
from pathlib import Path
from collections import Counter
def ar(x,y):
 p=1;s=0
 for _ in range(6):
  s+=((x%3+y%3)%3)*p;x//=3;y//=3;p*=3
 return s
neg=[ar(i,i) for i in range(729)]
def rep(i):return min(i,neg[i])
def sec(u,v):return (rep(ar(u,v)),rep(ar(u,neg[v])))
coreblocks=[[0,1,4,13],[0,2,5,14],[0,3,6,7],[1,2,8,15],[1,3,9,10],[2,3,11,12]]
covers={pair for bb in coreblocks for pair in itertools.combinations(sorted(bb),2)}
singles=[(h,x) for h in range(4) for x in range(4,19) if (h,x) not in covers]
required=[*itertools.combinations([13,14,15,17,18],2),(16,17),(16,18)]
existing=[(i,a,b) for i,B in enumerate(coreblocks) for a,b in itertools.combinations(B,2)]+[(6+k,a,b) for k,(a,b) in enumerate(singles)]
def assess(v):
 owned={}
 for tag,a,b in existing:
  for q in sec(v[a],v[b]):
   if q in owned:assert owned[q][0]==tag
   owned[q]=(tag,a,b)
 for j,(a,b) in enumerate(required):
  for q in sec(v[a],v[b]):
   if q in owned:return (q,owned[q],(42+j,a,b))
   owned[q]=(42+j,a,b)
 return None
classes=json.load(open('symmetry-284.json'));out=[]
for e in classes:
 for u,v,n in e['pairs']:
  wit=assess(e['core']+[u,v]);out.append(dict(id=len(out),witness=wit))
print('all',len(out),'excluded',sum(bool(x['witness']) for x in out),'survive',sum(not x['witness'] for x in out))
print('survivor IDs',[x['id'] for x in out if not x['witness']][:80])
Path('low-pairs-284.json').write_text(json.dumps(out)+'\n')
