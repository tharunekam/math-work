"""For every completed K section enumerate its full required heavy-mate graphs."""
from pathlib import Path
import numpy as np,json,sys,zlib,base64,hashlib
from itertools import combinations
from collections import Counter
def unpack(p):
 obj=json.loads(Path(p).read_text());raw=zlib.decompress(base64.b64decode(obj['zlib_base64']));assert hashlib.sha256(raw).hexdigest()==obj['sha256']
 return json.loads(raw)
G=np.arange(729)[:,None]//(3**np.arange(6))%3;powers=3**np.arange(6);neg=(-G%3)@powers;rep=np.minimum(neg,np.arange(729));rays=np.flatnonzero((rep==np.arange(729))&(rep!=0))
A=((G[:,None,:]+G[None,:,:])%3)@powers;lo=rep[A];hi=lo[:,neg];I=(G@G[rays].T%3==0).astype(np.int16)
def chord(a,b):return (int(lo[a,b]),int(hi[a,b]))
def graphs(V,w,B):
 jj=[sum(i in b for b in B) for i in range(19)]
 cap=[3*w[i]-4+jj[i] for i in range(19)];mn=[max(0,9*w[i]-22-jj[i]) for i in range(19)]
 heaviest=sorted([i for i in range(4,19) if mn[i]],key=lambda i:cap[i]-mn[i]);signed=set(heaviest)
 possible=[i for i in range(4,19) if cap[i]]
 covered={tuple(sorted(p)) for b in B for p in combinations(b,2)}
 singles=[(h,i) for h in range(4) for i in range(4,19) if (h,i) not in covered]
 occ={t for a,c in (*covered,*singles) for t in chord(V[a],V[c])};E=[]
 for a,b in combinations(possible,2):
  if a not in signed and b not in signed or (a,b) in covered:continue
  x,y=chord(V[a],V[b])
  if x not in occ and y not in occ:E.append((a,b,x,y))
 incident={h:[k for k,(a,b,_,_) in enumerate(E) if h in (a,b)] for h in heaviest}
 if any(len(incident[h])<mn[h] for h in heaviest):return
 def walk(level,sel,closed,count,used):
  if level==len(heaviest):yield [E[k][:2] for k in sel];return
  h=heaviest[level];pool=[k for k in incident[h] if k not in sel and not(closed&(1<<E[k][0]|1<<E[k][1])) and not({E[k][2],E[k][3]}&used) and all(count[a]<cap[a] for a in E[k][:2])]
  for n in range(max(0,mn[h]-count[h]),min(len(pool),cap[h]-count[h])+1):
   for take in combinations(pool,n):
    c=count.copy();u=used.copy();valid=True
    for k in take:
     a,b,x,y=E[k];c[a]+=1;c[b]+=1
     if c[a]>cap[a] or c[b]>cap[b] or x in u or y in u:valid=False;break
     u.update((x,y))
    if valid:yield from walk(level+1,sel+list(take),closed|(1<<h),c,u)
 F=I[V];budget=np.array(w)@F-2-3*sum(F[b].all(0) for b in B)-sum(F[a]*F[b] for a,b in singles)
 for es in walk(0,[],0,[0]*19,set()):
  yield es,bool(np.all(budget>=sum(F[a]*F[b] for a,b in es)))
def main():
 prefix=sys.argv[1];data=unpack(prefix+'-six-flat-census.json');layouts=json.load(open('templates-282.json'))
 full=[];stats=Counter()
 for i,u in enumerate(data):
  B=layouts[u['layout']]['blocks'];within=[];stats['cores']+=1
  for j,extra in enumerate(u['kept']):
   V=u['core']+extra;w=u['weights']+[3]*len(extra);stats['sections']+=1
   cases=[];ct=0
   for e,good in graphs(V,w,B):
    ct+=1
    if good:cases.append(e)
   stats.update(raw_graphs=ct,raw_sections=bool(ct),eligible_sections=bool(cases),eligible_graphs=len(cases))
   if cases:within.append(dict(index=j,graphs=cases))
  full.append(dict(core=i,sections=within))
  if (i+1)%20==0:print(i+1,stats,flush=True)
 raw=json.dumps(full,separators=(',',':')).encode();Path(prefix+'-six-flat-heavy.json').write_text(json.dumps(dict(counts=stats,sha256=hashlib.sha256(raw).hexdigest(),raw_bytes=len(raw),zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode()),separators=(',',':'))+'\n')
 print(stats,flush=True)
if __name__=='__main__':main()
