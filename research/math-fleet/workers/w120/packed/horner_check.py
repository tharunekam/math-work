from math import isqrt,prod
from pathlib import Path
from hashlib import sha256
import json
cap=99997; bits=40; root=isqrt(cap); keep=(1<<(bits*(cap+1)))-1
def row(q):
 def F(k,s):
  if not k or s>cap:return 0
  a=1+F(k-1,10*s)
  return sum(j*((a<<(bits*s*j))&keep) for j in range(1,10) if s*j<=cap)&keep
 return F(5,q)
def periodic(s,n):return ((1<<(bits*s*n))-1)//((1<<(bits*s))-1)
total=0
for q in range(1,root+1):
 n=cap//q-root
 tail=prod(map(int,str(q)))*(periodic(q,n)<<(bits*q*(root+1))) if n>0 else 0
 total+=row(q)+tail
total &= keep
mask=periodic(1,cap+1); assert (total+((1<<39)-78735)*mask)&((1<<39)*mask)==0
raw=total.to_bytes(5*(cap+1),'little')
dist=[int.from_bytes(raw[i:i+5],'little')for i in range(0,len(raw),5)]
independent=[0]*(cap+1)
for q in range(1,cap+1):
 w=prod(map(int,str(q)))
 for k in range(q,cap+1,q):independent[k]+=w
assert dist==independent
p=Path(__file__).parent/'horner-result.json';p.write_text(json.dumps({'limit':cap,'wordBits':bits,'strictThreshold':78735,'peak':max(dist),'argmax':dist.index(max(dist)),'mask':0,'identicalIndependentLanes':len(dist),'sha256LittleEndian5BytesEach':sha256(raw).hexdigest()},indent=2)+'\n')
print(p.read_text())
