import json,sys,math,collections,heapq
from pathlib import Path
rows=[json.loads(x) for x in open(sys.argv[1])]
records=[(int(r['q']),r['prime'],r['suggest'],r['checked']) for r in rows]
def prime(n): return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
def moduli(lo):
 ps=[];n=lo
 while len(ps)<20:
  if prime(n):ps.append(n)
  n+=1
 return ps
def train(rows,ratio=1.265):
 n=len(rows); ps=moduli(math.ceil(n*ratio/3))
 trials=[(ps[0],ps[1+i],ps[9+i]) for i in range(7)]
 for mods in trials:
  off=[0,mods[0],sum(mods[:2])];size=sum(mods)
  edges=[];degree=[0]*size;xor=[0]*size
  for i,(q,*_) in enumerate(rows):
   es=tuple(o+q%m for o,m in zip(off,mods));edges.append(es)
   for e in es:degree[e]+=1;xor[e]^=i
  queue=collections.deque(i for i,d in enumerate(degree) if d==1);stack=[]
  while queue:
   v=queue.pop()
   if degree[v]!=1:continue
   i=xor[v];stack.append((v,i))
   for e in edges[i]:
    degree[e]-=1;xor[e]^=i
    if degree[e]==1:queue.append(e)
  if len(stack)!=n:continue
  data=[0]*size
  for v,i in reversed(stack):
   e,f,g=edges[i];data[v]=(0 if rows[i][1] else 1)^data[e]^data[f]^data[g]
  for i,(e,f,g) in enumerate(edges):
   assert data[e]^data[f]^data[g]==(not rows[i][1])
  return mods,data
 return None,None
for extra in ([],[17,19,23,29,31]):
 print('wheel',extra)
 for bits in (28,30,32,34,36,38,40,42,44,48,80):
  keep=[x for x in records if x[0]<1<<bits and all(x[0]%p or x[0]==p for p in extra)]
  print(bits,len(keep),round(len(keep)*1.27/8),sum(x[2] for x in keep),sum(x[3] for x in keep),sum(x[2] for x in keep if x[1]),sum(x[3] for x in keep if x[1]))
if len(sys.argv)>2:
 bits=int(sys.argv[2]);primes=list(map(int,sys.argv[3].split(','))) if sys.argv[3]!='none' else []
 keep=[x for x in records if x[0]<1<<bits and all(x[0]%p or x[0]==p for p in primes)]
 for ratio in (1.25,1.27,1.30,1.35,1.4):
  mods,data=train(keep,ratio)
  if data:break
 if data:
  words=[sum(x<<j for j,x in enumerate(data[i:i+128])) for i in range(0,len(data),128)]
  obj=dict(bits=bits,primes=primes,moduli=list(mods),unique=len(keep),cells=len(data),raw_bytes=(len(data)+7)//8,words=[hex(w) for w in words],
   suggested_calls=sum(x[2] for x in keep),suggested_prime=sum(x[2] for x in keep if x[1]),checked_calls=sum(x[3] for x in keep),checked_prime=sum(x[3] for x in keep if x[1]))
  open('47-xor-hint.json','w').write(json.dumps(obj,separators=(',',':'))+'\n');print('trained',{k:v for k,v in obj.items() if k!='words'})
 else:print('no peel',len(keep))
