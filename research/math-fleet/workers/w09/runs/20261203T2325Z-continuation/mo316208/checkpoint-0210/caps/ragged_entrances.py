"""Enumerate independent cut positions of complete neutral motifs of one fixed bulk."""
import argparse,collections,itertools,json
from pathlib import Path
from fractions import Fraction

def make(q,packet,maxlag,maxwidth):
 group=collections.defaultdict(list)
 for a,b in packet:group[-a-b].append((-a,-b))
 proto=[]
 for es in group.values():
  assert not sum(Fraction(1,a-b) for a,b in es);mn=min(v for e in es for v in e);proto.append((mn%q,[(a-mn,b-mn) for a,b in es]))
 known=set()
 for lag in itertools.product(range(maxlag+1),repeat=len(proto)):
  if min(lag):continue
  ps=[s+q*k for k,(s,es) in zip(lag,proto)];off=min(ps);per=[[(p-off+a,p-off+b)for a,b in es] for p,(s,es) in zip(ps,proto)];m=0
  for tile in per:
   for a,b in tile:
    for x in range(a-q,-1,-q):m|=1<<(2*x)
    for x in range(b-q,-1,-q):m|=2<<(2*x)
  if m.bit_length()>2*maxwidth or m in known:continue
  known.add(m);assert sum(((m>>(2*j))&1)-((m>>(2*j+1))&1)for j in range(128))==1
  yield m,per,lag
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('json');p.add_argument('out');p.add_argument('--maxlag',type=int,default=5);p.add_argument('--width',type=int,default=64);a=p.parse_args();j=json.loads(Path(a.json).read_text());q=j['period'];ct=0;hs=collections.Counter()
 with open(a.out,'w') as f:
  for m,per,lag in make(q,j['edges'],a.maxlag,a.width):
   if a.width<=64:print(m&((1<<64)-1),m>>64,len(per),file=f)
   else:print('W',*(m>>(64*k)&((1<<64)-1)for k in range(4)),len(per),file=f)
   for k,t in enumerate(per):print(len(t),q if k==len(per)-1 else 0,*(u for e in t for u in e),file=f)
   ct+=1;hs[sum(((m>>(4*i))&1)-((m>>(4*i+1))&1) for i in range(64))]+=1
 print(ct,dict(hs))
