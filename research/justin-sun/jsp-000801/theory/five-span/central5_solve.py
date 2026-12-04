"""All-height exact branching on the fifteen unambiguous five-generator families."""
from central5_probe import *
from functools import lru_cache
from collections import Counter
import sys,json,time,hashlib,math
def run(case):
 cert=[]
 vs,A,gg=setup(case); roots=rays(A)
 assert len(roots) and np.all(roots.sum(axis=0)@A.T>0)
 # Unlike a primitive normal, a ray has a prescribed direction in the cone.
 def scaled(v):
  return tuple(int(x)//math.gcd(*v) for x in v)
 def clip(R,h):
  dots=R@h
  z={tuple(row) for row in R[dots==0]}
  for i in np.flatnonzero(dots>0):
   for j in np.flatnonzero(dots<0):
    z.add(scaled(tuple(int(dots[i])*int(b)-int(dots[j])*int(a) for a,b in zip(R[i],R[j]))))
  return tuple(sorted(z))
 choices=list(combinations(range(len(vs)),6));random.Random(223).shuffle(choices)
 @lru_cache(None)
 def raw(c):return sig@vs[list(c)]
 @lru_cache(None)
 def normalized(v): return norm(v)
 counts=Counter()
 @lru_cache(None)
 def prove(encoded):
  assert all(abs(int(x))<2**52 for row in encoded for x in row)
  R=np.array(encoded,dtype=np.int64)
  entry={'rays':[[int(x) for x in row] for row in encoded]};cert.append(entry)
  counts['nodes']+=1
  guards=np.asarray(sorted(gg),dtype=np.int64); idx=np.flatnonzero(np.all(guards@R.T==0,axis=1))
  if len(idx):
   entry['guard']=guards[idx[0]].tolist()
   counts['guard']+=1;return True
  if len(R)==1 and any(x%2==0 for x in R[0]):
   entry['impossible_odd_line']=True
   counts['parity_line']+=1;return True
  best=None;bestc=None
  for pos,c in enumerate(choices):
   m=raw(c); vals=m@R.T
   if np.any(np.all(vals==0,axis=1)):continue
   m=m[(np.min(vals,axis=1)<0)&(np.max(vals,axis=1)>0)]
   subs=set()
   for v in m:
    h=normalized(tuple(v))
    if h in gg or sum(h)%2:continue
    subs.add(h)
   if not subs:
    entry['six']=list(c)
    counts['six_direct']+=1;return True
   if best is None or len(subs)<len(best):best=subs;bestc=c
   if pos>=80 and len(best)<=8 or pos>=400:break
  if best is None:
   print('NO_BRANCH',case,encoded,flush=True);return False
  entry['six']=list(bestc)
  counts['split']+=1
  for h in sorted(best):
   if not prove(clip(R,np.asarray(h,dtype=np.int64))):return False
  return True
 start=time.monotonic()
 ok=prove(tuple(sorted(tuple(row) for row in roots)))
 target=Path(__file__).resolve().parent/'certificates';target.mkdir(exist_ok=True)
 (target/f'case{case:02d}.json').write_text(json.dumps(dict(case=case,nodes=cert),separators=(',',':'))+'\n')
 print(json.dumps(dict(case=case,pass_all=ok,root_rays=len(roots),counts=counts,cached=prove.cache_info().hits,seconds=round(time.monotonic()-start,2))),flush=True)
 return ok
if __name__=='__main__':
 for i in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(15)):
  if not run(i):sys.exit(1)
