"""Static grouped rANS for exact geometric proof pivots, using only natural literals."""
from collections import Counter
import struct,gzip,json,sys
from pathlib import Path
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from reason_codec import trace
from render import table
def main(mode):
 rows,n,ng,_=trace(mode);v=memoryview(gzip.decompress((N/(mode+'-topo-order.bin.gz')).read_bytes()));at=0;events=[];H=[Counter() for _ in rows]
 while at<len(v):
  m=int.from_bytes(v[at:at+2],'little');at+=2;h=struct.unpack_from('<'+'H'*m,v,at);at+=2*m;cl=set(rows[h[-1]]);es=[]
  for j in reversed(h[:-1]):
   x=next(k for k in rows[j] if k^1 in cl);r=sorted(rows[j]).index(x);H[j][r]+=1;es.append((j,r));cl=(cl|set(rows[j]))-{x,x^1}
  assert cl==set(rows[n+len(events)]);events.append(es)
 stats=[];job=Q/('pivot-ans-'+mode);job.mkdir(exist_ok=True)
 for M in [8,16,32]:
  for K in [1,2,3,4]:
   models=[];mapping={};ids=[];maps=[]
   for c in H:
    pairs=c.most_common(K);extra=sum(c.values())-sum(k for _,k in pairs)
    if extra:pairs.append((31,extra))
    if not pairs:pairs=[(0,1)]
    fs=[max(1,int(k*M/sum(v for _,v in pairs))) for _,k in pairs]
    while sum(fs)<M:
     i=max(range(len(fs)),key=lambda i:pairs[i][1]/(fs[i]+0.5));fs[i]+=1
    while sum(fs)>M:
     i=min((i for i in range(len(fs)) if fs[i]>1),key=lambda i:pairs[i][1]/(fs[i]-0.5));fs[i]-=1
    key=tuple((p[0],f) for p,f in zip(pairs,fs));key=tuple(sorted(key))
    if key not in mapping:mapping[key]=len(models);models.append(key)
    ids.append(mapping[key]);a=0;mp={}
    for k,f in key:mp[k]=a,f;a+=f
    maps.append(mp)
   # Reorder models by weighted usage, shrinking the common high-order codes.
   fq=Counter(ids);order=sorted(range(len(models)),key=lambda i:-fq[i]);oi={v:k for k,v in enumerate(order)};models=[models[i] for i in order];ids=[oi[i] for i in ids]
   entries=[]
   for m in models:
    z=0;s=0
    for r,f in m:
     for k in range(f):z|=(r+(s<<5)+((f-1)<<10))<<(15*(s+k))
     s+=f
    entries.append(z)
   words=[]
   for ev in events:
    z=1
    for j,r in reversed(ev):
     mp=maps[j];key=r
     if key not in mp:z=(z<<5)+r;key=31
     a,f=mp[key];z=(z//f)*M+a+z%f
    init=z
    for j,r in ev:
     k=z%M;p=(entries[ids[j]]>>(15*k))&32767;got=p%32;a=(p>>5)%32;f=1+(p>>10);z=(z//M)*f+k-a
     if got==31:got=z%32;z>>=5
     assert got==r
    assert z==1;words.append(init)
   # Store cumulative cut boundaries compactly instead of the repeated decoding lookup slots.
   lut=[]
   for m in models:
    w=0;a=0
    for r,f in m:a+=f;w=(w<<11)+(r<<6)+a
    lut.append(w)
   def pack_page(xs,w):return [sum(x<<(i*w) for i,x in enumerate(xs[a:a+32])) for a in range(0,len(xs),32)]
   width=max(ids).bit_length();t=table('predKey',pack_page(ids,width))+table('predModel',lut)+table('pivotCode',words)
   est=len(t.encode());stats.append((est,M,K,len(models),width,sum(x.bit_length() for x in words)))
   if est==min(a[0] for a in stats):
    (job/'tables.lean').write_text(t);(job/'model.json').write_text(json.dumps({'M':M,'K':K,'width':width,'models':len(models),'table_bytes':est,'selected_all':True})+'\n')
   print(M,K,len(models),est,flush=True)
 (job/'estimates.json').write_text(json.dumps(stats)+'\n')
if __name__=='__main__':main(sys.argv[1])

