"""Check individual equality, separation and signed-orbit witnesses independently of the discovery enumeration."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from zlib import decompress
import numpy as np

H=Path(__file__).resolve().parent;N=2187
def sha(b):return sha256(b).hexdigest()
def add(x,y):return ((x+y)%3)+3*add(x//3,y//3) if x or y else 0
neg=[add(x,x) for x in range(N)]
def sub(x,y):return add(x,neg[y])
def axis(x,y):return min(sub(x,y),sub(y,x))
def read(p):return json.loads(p.read_bytes())

def main():
 arg=ArgumentParser(description=__doc__)
 for name in ('groups','old_exterior','signed','proof','delta'):arg.add_argument(name,type=Path)
 a=arg.parse_args()
 signed=a.signed.read_bytes();assert sha(signed)=='fc9dac724d0d4a9c2e13187153f4c0e91995527f19a8b19e8e9b5b68da783808'
 assert sha(a.groups.read_bytes())=='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc'
 labels=np.memmap(a.groups,dtype='<u4',mode='r')
 ex=a.old_exterior.read_bytes();assert sha(ex)=='89e587f5752bad082f5532a0f04e0f3bdff9290c6e34999fd55a8b2590177c3e'
 raw=decompress(b64decode(read(H/'nonvector-fragments.json')['data']));assert sha(raw)=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad'
 X=[set(r[1]) for r in json.loads(raw)]
 base=read(H/'direct-census.json')['sample_record']
 D={1:0,2:0}
 for triple in base['specification']:
  pts=[int(''.join(map(str,base['rows'][j])),3)*3+(base['phases'][j]+(i==2))%3 for i,j in enumerate(triple)]
  t=add(pts[0],add(*pts[1:]))
  for x,y in combinations(pts,2):
   for d in [sub(x,y),sub(y,x)]:assert D.setdefault(d,t)==t
 def bit(b,n):return bool(b[n//8]>>(n%8)&1)
 ns=set(read(H/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
 ns.update(d for d in range(1,N) if bit(signed,d*N))
 for d,t in D.items():
  if t:ns.update([min(d,neg[d]),min(t,neg[t])])
 def nonlinear(x,y,z):
  assert len({x,y,z})==3
  t=add(x,add(y,z))
  return any((D.get(d,t)!=t) or (not t and d in ns) or bit(signed,d*N+t) for d in [axis(x,y),axis(x,z),axis(y,z)]) or (t and D.get(min(t,neg[t]))==0)
 state=np.zeros(len(labels),dtype=np.uint8)
 for i,byte in enumerate(ex):
  while byte:
   v=byte&-byte;state[labels[8*i+v.bit_length()-1]]=2;byte-=v
 prev=read(H/'general-pairs-third-census.json')
 for row in prev['conditional_shared_line_rejections']+prev['affine_and_native_rejections']:state[labels[row[0]]]=2
 for f,pts in enumerate(X):
  for z in pts:
   c=labels[N*f+z];assert state[c]!=2;state[c]=1
 before=state.copy();parent={}
 def root(c):
  while c in parent:
   if parent[c] in parent:parent[c]=parent[parent[c]]
   c=parent[c]
  return c
 def C(f,z):return root(int(labels[N*f+z]))
 doc=read(a.proof);facts=read(a.delta)
 for op,d,f,x,h,y,side,u,side2,v in doc['events']:
  assert {x,add(x,d)}<=X[f] and {y,add(y,d)}<=X[h]
  s=sub(x,y)
  def position(k,z):
   assert k in (0,1) and z in X[h if k else f]
   return C(f,add(z,s)) if k else C(h,sub(z,s))
  def rigid(k,z):
   origin=y if k else x
   assert nonlinear(origin,add(origin,d),z)
   return position(k,z)
  c=rigid(side,u)
  if op=='E':
   q=rigid(side2,v)
   assert c!=q and not (state[c]|state[q])==3
   parent[max(c,q)]=min(c,q);state[min(c,q)]=state[c]|state[q]
  elif op=='T':
   assert f==h and s and v==min(s,neg[s]) and v in ns and not state[c];state[c]=2
  elif op=='F':
   assert state[position(side2,v)]==2 and not state[c];state[c]=2
  else:
   q=position(side2,v);assert op=='P' and state[c]==1 and not state[q];state[q]=1
 for row in doc['hypothetical_class_separations']:
  c,f,h,s,side,p,n,*U=row
  assert c==root(c) and state[c]==0 and len(U)==len(set(U))==n and n in (3,4)
  def active(i,z):
   q=C(i,z);return q==c or state[q]==1
  assert all(active(f,z) and active(h,sub(z,s)) for z in U)
  assert n==4 or nonlinear(*U)
  if side==2:assert f==h and s and p==min(s,neg[s]) and p in ns
  elif side==0:assert active(f,p) and state[C(h,sub(p,s))]==2
  else:assert side==1 and active(h,p) and state[C(f,add(p,s))]==2
  state[c]=2
 delta=bytearray(len(signed));record=set()
 for d,t,f,x,y,z in facts['new_witnesses']:
  assert x in X[f] and y in X[f] and len({x,y,z})==3
  assert before[labels[N*f+z]]!=2 and state[C(f,z)]==2 and (d,t) not in record
  A={axis(x,y),axis(y,z),axis(z,x)}
  assert d==min(A) and t==add(z,add(x,y)) and len(A)==(3 if t else 1)
  assert not(t and D.get(min(t,neg[t]))==0)
  for u in A:
   j=N*u+t;assert D.get(u,t)==t and not (not t and u in ns) and not bit(signed,j) and not bit(delta,j)
   delta[j//8]|=1<<(j%8)
  record.add((d,t))
 assert delta==decompress(b64decode(facts['bitmask_zlib_base64'])) and sha(delta)==facts['bitmask_sha256']
 union=bytes(x|y for x,y in zip(delta,signed));assert sha(union)==facts['combined_sha256'] and sum(v.bit_count() for v in union)==facts['combined_cells']
 # Recompute the number of newly exterior physical incidences without materializing a second full tableau.
 changes=np.array(sorted(parent),dtype='<u4')
 if len(changes):canon=np.array([root(int(q)) for q in changes],dtype='<u4')
 count=0
 for lo in range(0,len(labels),50000):
  old=labels[lo:lo+50000];new=old.copy()
  if len(changes):
   idx=np.minimum(np.searchsorted(changes,new),len(changes)-1);sel=changes[idx]==new;new[sel]=canon[idx[sel]]
  count+=int(np.count_nonzero((state[new]==2)&(before[old]!=2)))
 assert count==facts['new_exterior_cells']
 print(json.dumps({'equalities_and_consequents':len(doc['events']),'conditional_separations':len(doc['hypothetical_class_separations']),
                   'new_external_incidences':count,'new_forbidden_signed_orbits':len(record),'combined_cells':facts['combined_cells'],'sha256':sha(union)}))
if __name__=='__main__':main()
