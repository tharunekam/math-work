"""Screen the entire graph-compatible six-dimensional catalogue without selecting a projective basis again."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import itertools as it, json,sys
from collections import Counter
import numpy as np
g=SourceFileLoader('core','check-seven-cores.py').load_module()
G=g.V[:729,:6].astype(np.int16);A=((G[:,None,:]+G[None,:,:])%3)@g.powers[:6];Q=g.ray[A];M=Q[:,g.op[:729]]
rays=[x for x in range(1,729) if x==g.ray[x]];I=(G@G[rays].T%3==0).astype(np.int16)
def sec(a,b):return {int(Q[a,b]),int(M[a,b])}
L=json.load(open('templates-282.json'))
def enumerate_sections(C,negative,B,need_emit):
 w=[4]*4+[1]*8+[2 if c in negative else 3 for c in C[12:]]
 light_weight=sum(w); assert sum(t==2 for t in w)==3
 heavy=sum(t==3 for t in w);n0=len(C);need=4-heavy
 cover=set();used=set()
 for b in B:
  pp=list(it.combinations(sorted(b),2));cover.update(pp)
  current={t for a,c in pp for t in sec(C[a],C[c])};assert len(current)==9 and not used&current
  used|=current
 singles=[(h,j) for h in range(4) for j in range(4,n0) if (h,j) not in cover]
 for h in range(4):
  curr={t for a,j in singles if a==h for t in sec(C[a],C[j])};assert used.isdisjoint(curr);used|=curr
 C0=set(C);assert C0.isdisjoint(used) and len(C0)==len(C)
 bad=C0|used|{t for a,b in it.combinations(C,2) for t in sec(a,b)}
 pivbad=bad|{q for a in C for u in used for q in sec(a,u)}
 inside=[x for x in rays if x not in pivbad]
 extras=[];marks={}
 for x in rays:
  if x in bad:continue
  pts=[sec(h,x) for h in C[:4]]
  if any(t&used for t in pts) or any(a&b for a,b in it.combinations(pts,2)):continue
  extras.append(x);marks[x]=pts
 def pair(a,b):
  return C0.isdisjoint(sec(a,b)) and all(not marks[a][i]&marks[b][j] for i in range(4) for j in range(4) if i!=j)
 nb={x:{y for y in extras if y>x and pair(x,y)} for x in extras}
 def get(seq,options):
  if len(seq)==need:yield tuple(seq);return
  for a in options:
   nxt={b for b in nb[a]&options if all(b not in sec(c,a) for c in seq)}
   yield from get(seq+[a],nxt)
 section=list(get([],set(extras)));F=I[C]
 left=np.array(w)@F-2-3*sum(F[b].all(0) for b in B)-sum(F[h]*F[j] for h,j in singles)
 base=3-F[:4].sum(0);passed=[]
 for j in range(0,len(section),3000):
  t=np.array(section[j:j+3000],dtype=int);keep=np.all(left+base*I[t].sum(1)>=0,axis=1)
  passed.extend(t[keep].tolist())
 return dict(core=C,weights=w,inside_pivots=inside,eligible_heavies=len(extras),cap_sections=len(section),hyperplane_sections=len(passed),kept=passed)
def main():
 name=sys.argv[1] if len(sys.argv)>1 else 'eight'
 out=[];cnt=Counter()
 for ln in Path('standard-nine-six-positive.tsv' if name=='nine' else name+'-kernel-positives.tsv').read_text().splitlines():
  k,m,d,a,b,*v=map(int,ln.split())
  kernel=[a,b]
  if name=='nine':kernel.append(v.pop(0))
  if name=='ten-small':kernel.extend([v.pop(0),v.pop(0)])
  if d!=6:continue
  result=enumerate_sections(v[3:],set(v[:3]),L[k]['blocks'],True);out.append(dict(layout=k,mask=m,kernel=kernel,**result))
  cnt.update(dict(cores=1,with_inside=bool(result['inside_pivots']),pivots=len(result['inside_pivots']),cap=result['cap_sections'],lift=result['hyperplane_sections']))
  if len(out)%20==0:print(len(out),cnt,flush=True)
 import zlib,base64,hashlib
 raw=json.dumps(out,separators=(',',':')).encode();Path(name+'-six-flat-census.json').write_text(json.dumps(dict(criteria='K span of all light, maximum and weight-two points and included initial heavy points',counts=cnt,sha256=hashlib.sha256(raw).hexdigest(),raw_bytes=len(raw),zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode()),separators=(',',':'))+'\n')
 print(cnt,flush=True)
if __name__=='__main__':main()
