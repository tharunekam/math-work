"""Encode prescribed pivot literals by a shared per-row valuation and sparse deviations."""
from pathlib import Path
import struct,gzip,sys,json,random,time
from collections import Counter
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from reason_codec import trace
from render import table
from memo_cut import rice
def coordinates(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b
def main(mode):
 rows,n,ng,_=trace(mode);raw=memoryview(gzip.decompress((N/(mode+'-topo-order.bin.gz')).read_bytes()));at=0;requirements=[]
 while at<len(raw):
  m=int.from_bytes(raw[at:at+2],'little');at+=2;h=struct.unpack_from('<'+'H'*m,raw,at);at+=2*m;cl=set(rows[h[-1]]);pbits=nbits=0
  for j in reversed(h[:-1]):
   hits=[z for z in rows[j] if z^1 in cl];assert len(hits)==1;v=hits[0]
   for l in rows[j]:
    m=1<<(l//2)
    if (l%2)==int(l==v):pbits|=m
    else:nbits|=m
   cl=(cl|set(rows[j]))-{v,v^1}
  assert not pbits&nbits and cl==set(rows[n+len(requirements)]);requirements.append((pbits|nbits,pbits))
 t=time.monotonic();D=max(x.bit_length() for x,p in requirements)
 def center(ids,default):
  s=[0]*D
  for i in ids:
   mask,p=requirements[i]
   for x in coordinates(p):s[x]+=1
   for x in coordinates(mask^p):s[x]-=1
  return sum((1<<x) for x in range(D) if s[x]>0 or (s[x]==0 and default>>x&1))
 ix=list(range(len(requirements)));g=center(ix,0);result=[];job=Q/('pivot-model-'+mode);job.mkdir(exist_ok=True)
 for K in [8,16,32,64,96,128,192,256,400]:
  rng=random.Random(631);sample=rng.sample(ix,K);cs=[p|(g&~m) for m,p in [requirements[i] for i in sample]];ids=[0]*len(ix)
  for it in range(5):
   clusters=[[] for _ in range(K)]
   for i,(m,p) in enumerate(requirements):
    j=min(range(K),key=lambda j:((cs[j]^p)&m).bit_count());ids[i]=j;clusters[j].append(i)
   cs=[center(c,g) if c else cs[j] for j,c in enumerate(clusters)]
  delta=[(cs[j]^p)&m for j,(m,p) in zip(ids,requirements)]
  weights=sum(x.bit_count() for x in delta)
  proto=table('proto',[v^g for v in cs])
  w=K.bit_length();gid=table('valuationID',[sum(x<<(w*j) for j,x in enumerate(ids[t:t+32])) for t in range(0,len(ids),32)])
  alt=[]
  for sh in (4,5,6,7):
   vals=[rice(sorted(coordinates(x)),sh) for x in delta];src=table('correction',vals);alt.append((len(src),sh,src))
  _,sh,corr=min(alt)
  total=len(proto)+len(gid)+len(corr);r={'K':K,'corrections':weights,'max_delta':max(x.bit_count() for x in delta),'proto':len(proto),'groups':len(gid),'correction':len(corr),'shift':sh,'total':total,'secs':round(time.monotonic()-t,1)};result.append(r);print(r,flush=True)
  if total==min(z['total'] for z in result):
   text='import Init\nnamespace W386Val\n'+proto+gid+corr+'\ndef globalMask := '+hex(g)+'\nend W386Val\n';(job/'Tables.lean').write_text(text);(job/'best.json').write_text(json.dumps(r,indent=2)+'\n')
  (job/'trials.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])

