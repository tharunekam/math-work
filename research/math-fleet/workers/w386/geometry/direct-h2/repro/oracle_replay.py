"""Independently replay all 10,529 learned clauses with the bucket-proposed ordered hints on the actual geometric database."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip,json,sys,statistics,time
from h2_yes5 import Q
from render_endpoints import N
from central_search import formula,SPLIT
from source_descriptors import encode
mode=sys.argv[1] if len(sys.argv)>1 else 'all'; tag='mask-geom';q=Q/(tag+'-tables');core=json.loads((Q/(tag+'-core.json')).read_text());u,v,base,_=formula(SPLIT,2);src=sorted(core['input_indices'],key=lambda i:encode(base[i-1][0]));n=len(src);lns=core['learned_ids'];lmap={k:i for i,k in enumerate(lns)};index={s:i for i,s in enumerate(src)};families=[0]*10;want=[];freq=Counter();occ=[0]*2080;initial=[0]*5;db=[];seen=[];priors=[];nc=len(base)
def lit(k):return 2*(abs(k)-1)+int(k>0)
for i,j in enumerate(src):
 fam=encode(base[j-1][0])>>24;families[fam]|=1<<i
 c=base[j-1][1];m=sum(1<<lit(k) for k in c);db.append(m);initial[len(c)]|=1<<i
 for x in c:occ[lit(x)]|=1<<i
for l in gzip.open(Q/(tag+'-core.lrat.gz'),'rt'):
 a=list(map(int,l.split()));z=a.index(0);db.append(sum(1<<lit(k) for k in a[1:z]));priors.append([lmap[t] for t in a[z+1:-1] if t>nc]); gg=[x for x in a[z+1:-1] if x<=nc]; want.append(sum(1<<fam for fam in {encode(base[x-1][0])>>24 for x in gg}));freq.update(index[x] for x in gg)
hot=sum(1<<j for j,_ in freq.most_common(600)); masks={t:sum(g for j,g in enumerate(families) if t&(1<<j)) for t in set(want)};allm=sum(families)
def propose(i):
 active=masks[want[i]] if 'families' in mode else allm
 z,a,b,c,d=[v&active for v in initial];f=0;trail=[]
 def mark(k):
  nonlocal f,z,a,b,c,d
  if f&(1<<k):return
  hit=occ[k];off=hit|occ[k^1];f|=(1<<k)
  z|=a&hit;a=(a&~off)|(b&hit);b=(b&~off)|(c&hit);c=(c&~off)|(d&hit);d&=~off
 m=db[n+i]
 while m:
  l=m.bit_length()-1;mark(l);m^=1<<l
 p=iter(priors[i]);upcoming=next(p,None)
 for _ in range(1600):
  if z:trail.append(z.bit_length()-1);break
  favor=False
  if upcoming is not None and 'early' in mode:
   t=db[n+upcoming]&~f
   if t==0 or (t&(t-1))==0:favor=True
  if a and not favor:idx=((a&hot or a) if 'hot' in mode else a).bit_length()-1
  else:
   assert upcoming is not None,i;idx=n+upcoming;upcoming=next(p,None)
  rem=db[idx]&~f
  if not rem:trail.append(idx);break
  l=rem.bit_length()-1
  if rem!=1<<l or f&(1<<(l^1)):
   assert not a or favor,(i,idx);continue
  mark(l^1);trail.append(idx)
 else:raise ValueError('fuel')
 # A fresh strict RUP audit is the authority for every emitted exact hint.
 f=db[n+i]
 for k,idx in enumerate(trail):
  assert idx<n+i;rem=db[idx]&~f
  if k==len(trail)-1:assert not rem,(i,idx)
  else:
   assert rem and not rem&(rem-1);f|=1<<((rem.bit_length()-1)^1)
 return trail
data=[];d=sha256();t=time.monotonic()
for i in range(len(lns)):
 h=propose(i);d.update((' '.join(map(str,h))+'\n').encode());data.append(len(h))
assert db[-1]==0
o={'input_count':n,'learned_count':len(data),'measured_plans':sum(data),'longest':max(data),'hardest':data.index(max(data)),'median':statistics.median(data),'average':sum(data)/len(data),'fastest':data.index(min(data)),'output_sha256':d.hexdigest(),'elapsed':round(time.monotonic()-t,2),'all_rows_strictly_verified':True,'final_empty':True};(q/('checked-oracle-'+mode+'.json')).write_text(json.dumps(o,indent=2)+'\n');(q/('costs-'+mode+'.json')).write_text(json.dumps(data));print(o)

