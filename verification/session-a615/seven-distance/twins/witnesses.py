import itertools
perm=[p for p in itertools.permutations(range(6)) if all((p[i]^p[i+1])==1 for i in (0,2,4))]
def image(w,p):return sum(((w>>p[k])&1)<<k for k in range(6))

from pathlib import Path
from collections import Counter
import re
matrix = Path(__file__).resolve().parents[4] / "lemmas/ClassifierTwinsMatrix.lean"
seeds = [int(v,16) for v in re.findall(r"0x([0-9a-f]+)",matrix.read_text())]
assert len(seeds)==174
def pack(a,sz):return sum(x<<(sz*i) for i,x in enumerate(a))
def orbit():
 out={}
 for k,x in enumerate(seeds):
  rows=[(x>>(6*i))&63 for i in range(6)]
  cols=[sum((rows[j]>>i&1)<<j for j in range(6)) for i in range(6)]
  for t in (0,1):
   r=cols if t else rows
   for j,q in enumerate(perm[:48 if k<9 else 8]):
    a=[sum((w>>i&1)<<q[i] for i in range(6)) for w in r]
    for i,p in enumerate(perm[:48 if k<9 else 8]):
     u=[0]*6
     for ii,idx in enumerate(p):u[idx]=a[ii]
     out.setdefault(tuple(u),k+i*256+j*2**14+t*2**20)
 return out
orbs=orbit()
counts=Counter(sum(r.bit_count() for r in t) for t in orbs)
assert counts=={8:10784,9:2432,10:128,11:3072,12:5760}
assert {w%256 for w in orbs.values()}==set(range(174))
print("Matrices with prescribed distinguished vertices",len(orbs),dict(sorted(counts.items())))
def table(p):
 v=[pack(x,3) for x in p]
 return hex(pack(v,18))
import json
result={'perms':table(perm),'inverse':table([[p.index(x) for x in range(6)] for p in perm]),'pages':{}}
for typ in [12,11,10]:
 rows=[range(64) if typ>=11 else range(0,64,2)]*6
 rows=[[w for w in a if w.bit_count()<=2 and not(w & w>>1 &21) and (typ>=11 or i!=0 or w==0) and (typ>=11 or i!=1 or not(w&2)) and (typ<=10 or w.bit_count()==2-int(typ==11 and i==0))] for i,a in enumerate(rows)]
 tiles=[[(x,y) for x in rows[2*i] for y in rows[2*i+1] if not(x&y) and (x<=y or i==0)] for i in range(3)]
 choices=sorted({min((image(x,p),image(y,p)) for p in perm if typ==12 or p[0]==0) for x,y in tiles[0]})

 pages=[]
 tx=tiles[1]
 print(typ,len(choices),len(tx),[rows[i] for i in (0,1,2)])
 for a,b in choices:
  ws=[]
  for (c,d),(e,f) in itertools.product(tx,tx):
   if (c,d)>(e,f):continue
   r=(a,b,c,d,e,f)
   if sum(k.bit_count() for k in r) < min(8,typ):continue
   if (a|b)&(c|d)&(e|f):continue
   if typ==11 and ((a|b)&(c|d)|(a|b)&(e|f)|(c|d)&(e|f))&1: continue
   v=orbs[r]
   k=v%256;p=perm[(v>>8)&63];q=perm[(v>>14)&63];t=v>>20
   assert all(((r[p[j if t else i]]>>q[i if t else j])&1)==((seeds[k]>>(6*i+j))&1)for i in range(6)for j in range(6))
   ws.append(v)
  pages.append([a,b,len(ws),hex(pack(ws,21))])
 print(typ,[x[2] for x in pages],sum(x[2] for x in pages))
 result['pages'][typ]=pages
print(json.dumps(result))
