"""Decode all semantic and numerical tables directly from the 463 KB standalone canonical H2 candidate."""
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import json,re,time
from h2_yes5 import Q
from render_endpoints import N
from central_search import formula,SPLIT
from source_descriptors import encode
src=next((Q/'proofs').glob('*.lean'));s=src.read_text();raw=src.read_bytes();n=6910;m=10529
def rows(name):
 entries=[]
 for l in s.splitlines():
  if l.startswith('private def '+name+'Block'):
   entries.extend((int(a,16),int(b,16)) for a,b in re.findall(r'\(0x([a-f0-9]+),0x([a-f0-9]+)\)',l))
 assert entries,name
 @lru_cache(None)
 def get(i):
  d,arr=entries[i>>4];j=i&15
  if d<65536:return (arr>>(d*j))&((1<<d)-1)
  z=d-65536;k=z&31;b=(z>>(5+k*j));msk=(1<<k)-1
  a=b&msk;e=(b>>k)&msk;return (arr>>a)&((1<<(e-a))-1)
 return get
geo,rank,diff,where,index,payload=map(rows,['sourceGroup','ranks','delta','occ','priorIndex','priorBits'])
u,vs,rs,cnf=formula(SPLIT,2);raw_table={encode(k):v for k,v in rs};assert len(raw_table)==len(rs)
src_clauses=[];tags=[];occ0=[0]*2080;initial=[0]*5
for j in range(n):
 d=geo(j>>4);k=d>>28&31;v=(d&((1<<28)-1))+((d>>(33+k*(j&15)))&((1<<k)-1));cl=raw_table[v];tags.append(v);a=[2*(abs(x)-1)+int(x>0) for x in cl];mask=sum(1<<l for l in a);src_clauses.append(mask);initial[len(a)]|=1<<j
 for t in a:occ0[t]|=1<<j
assert sorted(set(tags))==tags
def sparse(w,code):
 k=w&15;w>>=4;x=0;m=0
 while w>1:
  a=(w^(w+1)).bit_length()-1;w>>=a+1;x+=(a<<k)+(w&((1<<k)-1));w>>=k;m|=1<<code(x)
 return m
occ=[sparse(where(i),lambda t:t) for i in range(2080)];assert occ==occ0
assert initial==[int(re.search(r'def init'+str(i)+r' : Nat := (0x\w+)',s).group(1),16) for i in range(5)]
wmap,mm=map(int,re.search(r"def phys \(j : Nat\).*?>>> \((\d+)\*.*?&&& (\d+)$",s,re.M).groups())
def phys(j):return (rank(j>>5)>>(wmap*(j&31)))&mm
db=src_clauses.copy();depth=[];hs=[]
for i in range(m):
 w=diff(i)
 if w&1:
  y=w>>1;digits=(y^(y+1)).bit_length();dist=(y>>digits)&((1<<(3*digits))-1);j=i-dist-1;assert j>=0
  x=sparse(y>>(4*digits),phys)^db[n+j];depth.append(depth[j]+1)
 else:x=sparse(w>>1,phys);depth.append(0)
 db.append(x);p=i>>5;j=i&31;hdr=index(p);b=hdr&15;v=hdr>>4;msk=(1<<b)-1;off=(v>>(b*j))&msk;end=(v>>(b*(j+1)))&msk;left=end-off;assert left>=0;bits=payload(p)>>off;h=[]
 while left:
  if bits&1:
   y=bits>>1;k=(y^(y+1)).bit_length()-1;dist=(1<<k)+((y>>(k+1))&((1<<k)-1))-1;jj=i-dist-1;step=2*k+2
  else:jj=(bits>>1)&16383;step=15
  assert jj>=0 and jj<i and step<=left;h.append(jj);bits>>=step;left-=step
 hs.append(h)
assert max(depth)==2 and not db[-1]
import gzip
ref=Q/'mask-geom-core.lrat.gz';dmap={x:i for i,x in enumerate(json.loads((Q/'mask-geom-core.json').read_text())['learned_ids'])}
for i,line in enumerate(gzip.open(ref,'rt')):
 a=list(map(int,line.split()));at=a.index(0);expected=sum(1<<(2*(abs(t)-1)+int(t>0)) for t in a[1:at]);assert db[n+i]==expected,('row',i,db[n+i],expected)
 exhs=[dmap[t] for t in a[at+1:-1] if t>len(rs)];assert hs[i]==exhs,('hints',i,hs[i],exhs)

t0=time.monotonic();dig=sha256();steps=[]
for i in range(m):
 f=0;z,b1,b2,b3,b4=initial;take=[]
 def mark(l):
  global f,z,b1,b2,b3,b4
  if f&(1<<l):return
  a=occ[l];off=a|occ[l^1];f|=1<<l;z|=b1&a;b1,b2,b3,b4=(b1&~off)|(b2&a),(b2&~off)|(b3&a),(b3&~off)|(b4&a),b4&~off
 x=db[n+i]
 while x:
  l=x.bit_length()-1;mark(l);x^=1<<l
 prior=iter(hs[i])
 for t in range(1600):
  if z:take.append(z.bit_length()-1);break
  if b1:j=b1.bit_length()-1
  else:j=n+next(prior)
  c=db[j]&~f
  if not c:take.append(j);break
  l=c.bit_length()-1
  if c&(c-1) or f&(1<<(l^1)):
   assert not b1;continue
  take.append(j);mark(l^1)
 else:raise ValueError(('fuel',i))
 # Validate every proposal only against the preceding actual clause masks.
 f=db[n+i]
 for a,j in enumerate(take):
  assert 0<=j<n+i;free=db[j]&~f
  if a==len(take)-1:assert not free
  else:assert free and not free&(free-1);f|=1<<((free.bit_length()-1)^1)
 dig.update((' '.join(map(str,take))+'\n').encode());steps.append(len(take))
r={'source':src.name,'source_sha256':sha256(raw).hexdigest(),'physical_bytes':len(raw),'canonical_reduction_git_blob':SPLIT,'cnf_sha256':sha256(cnf).hexdigest(),'all_actual_geometric_clauses_bound':n,'all_actual_incidence_sets_bound':2080,'learned_masks_decoded':m,'max_delta_depth':max(depth),'decoded_learned_hints':sum(map(len,hs)),'strict_unit_or_final_conflict_checks':sum(steps),'longest':max(steps),'last_is_empty':not db[-1],'effective_order_sha256':dig.hexdigest(),'exact_source_numerical_replay':True,'elapsed_seconds':round(time.monotonic()-t0,2)}
q=Q/'mask-geom-tables';previous=json.loads((q/'checked-oracle.json').read_text());assert r['effective_order_sha256']==previous['output_sha256'] and r['strict_unit_or_final_conflict_checks']==previous['measured_plans']
(Q/'direct-source-replay.json').write_text(json.dumps(r,indent=2)+'\n');print(r,flush=True)

