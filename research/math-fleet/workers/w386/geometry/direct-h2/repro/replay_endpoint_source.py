"""Reconstruct and replay every Horn/RUP step by reading the final standalone Lean source's numerical tables."""
from pathlib import Path
from functools import lru_cache
import json,re,sys,hashlib
from render_endpoints import OUT,KEYS,scenario,R
from source_descriptors import encode
def main(key):
 rec=json.loads((OUT/(key+'-flat1.json')).read_text());p=OUT/rec['source'];data=p.read_bytes();s=data.decode();assert hashlib.sha256(data).hexdigest()==rec['sha256']
 def num(rx,t=s):return int(re.search(rx,t).group(1))
 def blocks(name):
  out=[]
  for l in s.splitlines():
   if not l.startswith('private def '+name+'Block'):continue
   for x,y in re.findall(r'\(0x([a-f0-9]+),0x([a-f0-9]+)\)',l):out.append((int(x,16),int(y,16)))
  assert out,name
  @lru_cache(None)
  def get(i):
   d,w=out[i>>4];k=i&15
   if d<65536:off=k*d;sz=d
   else:
    m=d-65536;st=m%32;y=m>>(5+st*k);mask=(1<<st)-1;off=y&mask;sz=(y>>st&mask)-off
   assert sz>=0
   return (w>>off)&((1<<sz)-1)
  return get
 src,rank,learn,tabA,tabB,pair,reason=map(blocks,['sourceGroup','ranks','learned','symbolA','symbolB','grammarPair','reason'])
 u,v,rows,raw=scenario(key);canonical={encode(k):c for k,c in rows};assert len(canonical)==len(rows)
 def litmask(c):return sum(1<<(2*(abs(x)-1)+int(x>0)) for x in c)
 n=rec['base'];m=rec['learned'];db=[];seen=set()
 for i in range(n):
  d=src(i>>4);width=(d>>28)&31;tag=(d&((1<<28)-1))+((d>>(33+width*(i&15)))&((1<<width)-1))
  assert tag not in seen;seen.add(tag);db.append(litmask(canonical[tag]))
 assert sum(1 for t in seen if canonical[t] in [rows[-2][1],rows[-1][1]])==2
 rw=num(r'def phys \(j : Nat\).*?>>> \((\d+)\*');rs=num(r'let r := prev\+\(q <<< (\d+)\)');rmax=num(r'def mask \(j : Nat\) := decode (\d+)')
 sw=num(r'def symbol \(src : Nat → Nat\).*?>>> \((\d+)\*');root=num(r'symbol symbolBRead \(offset\+\(\(bits >>> (\d+)\)');low=num(r'\(\(\(v >>> 5\) <<< (\d+)\)');base=num(r'if t < (\d+) then t :: tail');pw=num(r'expand n \(\(pair >>> (\d+)\)');lim=num(r'def reasonLocal \(i : Nat\) := \(decodeTokens (\d+)');dmax=num(r'foldr \(expand (\d+)\) \[\]')
 def symbol(tab,i):return (tab(i>>5)>>(sw*(i&31)))&((1<<sw)-1)
 @lru_cache(None)
 def expand(x,d):
  if x<base:return (x,)
  assert d>0;k=x-base;z=pair(k>>4)>>(2*pw*(k&15));return expand(z&((1<<pw)-1),d-1)+expand((z>>pw)&((1<<pw)-1),d-1)
 hsum=0;learned_lits=0;highest=0;hhash=hashlib.sha256()
 for i in range(m):
  code=learn(i);prev=0;x=0;t=0
  while code>1:
   a=(code^(code+1)).bit_length()-1;code>>=a+1;prev+=(a<<rs)+(code&((1<<rs)-1));code>>=rs;b=(rank(prev>>5)>>(rw*(prev&31)))&((1<<rw)-1);assert not x>>b&1;x|=1<<b;t+=1
  assert code==1 and t<=rmax;learned_lits+=t;bits=reason(i);ids=[];cnt=0
  while bits>1:
   a=symbol(tabA,bits&((1<<root)-1))
   if a%32==0:a=symbol(tabB,(a>>10)+((bits>>root)&((1<<((a>>5)&31))-1)))
   k=a&31;assert k>0;bits>>=k;tok=((a>>5)<<low)+(bits&((1<<low)-1));bits>>=low;ids.extend(expand(tok,dmax));cnt+=1
  assert bits==1 and cnt<=lim and ids;f=x;target=n+i
  for j,ref in enumerate(ids):
   assert 0<=ref<target;free=db[ref]&~f
   if j==len(ids)-1:assert free==0,(target,ref)
   else:
    assert free and free&(free-1)==0,(target,ref,free);v=(free.bit_length()-1)^1
    assert not f&(1<<v);f|=1<<v
  db.append(x);hsum+=len(ids);highest=max(highest,len(ids));hhash.update(bytes(' '.join(map(str,ids))+'\n','ascii'))
 assert db[-1]==0 and hsum==rec['checks']
 out={'case':key,'source_sha256':rec['sha256'],'raw_cnf_sha256':hashlib.sha256(raw).hexdigest(),'geometric_rows_reconstructed':n,'both_new_units_actually_used':True,'start_literals':sum(x.bit_count() for x in db[:n]),'learned_clauses':m,'learned_literals':learned_lits,'strict_unit_and_terminal_steps':hsum,'max_hints':highest,'hints_sha256':hhash.hexdigest(),'final_empty':True,'physical_bytes':len(data)}
 (OUT/(key+'-source-replay.json')).write_text(json.dumps(out,indent=2)+'\n');print(key,n,m,hsum,highest,out['final_empty'],flush=True)
if __name__=='__main__':
 for k in sys.argv[1:]:main(k)

