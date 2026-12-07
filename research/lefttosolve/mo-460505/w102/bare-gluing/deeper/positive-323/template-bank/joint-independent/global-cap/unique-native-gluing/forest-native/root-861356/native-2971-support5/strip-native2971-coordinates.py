"""Test just the previously certified physical operations on the original specimen."""
from pathlib import Path
import argparse,base64,hashlib,json,struct,zlib,itertools
from array import array
from collections import Counter
import sys
N=2187
def add(a,b):
 r=0
 for w in (1,3,9,27,81,243,729):
  r+=(a+b)%3*w;a//=3;b//=3
 return r
neg=[add(a,a)for a in range(N)]
def sub(a,b):return add(a,neg[b])
def axis(a,b):
 d=sub(a,b);return min(d,neg[d])
def key(x,y,z):
 t=add(add(x,y),z);return min(axis(x,y),axis(y,z),axis(z,x))*N+t
def read(pin,name):
 return json.loads((Path('inputs')/(pin+'-'+name)).read_bytes())
def raw(q,k='zlib_base64'):
 return zlib.decompress(base64.b64decode(q[k]))
def h(b):return hashlib.sha256(b).hexdigest()
def leb(b):
 t=sh=0
 for v in b:
  t|=(v&127)<<sh
  if v&128:sh+=7
  else:yield t;t=sh=0
 assert not sh
def base_signs():
 q=read('29404cd6ed5e1e34980068ddb9c6af26f12ac82e','native-59984-physical.json');b=raw(q,'grouped_zlib_base64');pos=0;out={0}
 for j in range(36):
  s,n=struct.unpack_from('<BH',b,pos);pos+=3;assert s==j;common=None
  for _ in range(n):
   *ds,nr=struct.unpack_from('<14H',b,pos);pos+=28
   for r in range(nr):
    i,p,q,z,c=struct.unpack_from('<H3BI',b,pos);pos+=9
    totals=[0]+[neg[ds[a&15]]if a&16 else ds[a&15] for a in (p,q,z)]
    fams={N*min(d for k,d in enumerate(ds) if(c>>(k*2))&3==ix)+t for ix,t in enumerate(totals) if ix}
    if common is None:common=fams
    else:common.intersection_update(fams)
  assert len(common)==1;out.update(common)
 assert pos==len(b);out.discard(0);out.add(N);assert len(out)==37
 return out
def all_arms(k):
 d,t=divmod(k,N);return {d,min(add(d,t),neg[add(d,t)]),min(sub(d,t),neg[sub(d,t)])}
def base_state():
 cla=read('d6251ffecd94f019b9adf77e07b5fc4aeaef88a6','manifest.json')
 K=array('I',range(3481*N))
 for shard in cla['shards']:
  q=read(shard['commit'],shard['file']);b=raw(q);assert h(b)==q['uncompressed_sha256']
  z=iter(leb(b));root=0
  for v in z:
   root+=v;n=next(z);idx=root
   for _ in range(n):
    idx+=next(z);K[idx]=root
 assert h(K.tobytes())=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
 F=bytearray()
 for name in ['bare-physical-flags-0','bare-physical-flags-1150','bare-physical-flags-2300','bare-physical-flags-3450']:
  p=next(Path('inputs').glob('*-'+name+'.json'));F.extend(raw(json.loads(p.read_bytes()),'flags_zlib_base64'))
 assert h(F)=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
 return K,F
def strip(cert,K,F,original,blocked):
 N=2187
 edges=[[i,y,z]for i,y,z,*_ in cert['trace']]
 term=cert['terminal']
 if term[0]=='line':edges.append(term[3])
 derived={key(i%N,y,z)for i,y,z in edges}-original
 def test(candidate):
  facts=set(candidate)|original
  assignments={}
  for k in facts:
   for d in all_arms(k):
    if d in assignments and assignments[d]!=k%N:return False
    assignments[d]=k%N
  known={}
  def val(i):return F[i]or known.get(K[i],0)
  again=True
  while again:
   again=False
   for i,y,z in edges:
    if not val(i)==1 or key(i%N,y,z)not in facts:continue
    off=i-i%N;u,v=val(off+y),val(off+z)
    if u and v and u!=v:return True
    if u!=v:
     known[K[off+(z if u else y)]]=u or v;again=True
  if term[0]=='line':return False
  _,f,g,s,common,why,apart=term
  if not all(val(f*N+x)==val(g*N+sub(x,s))==1 for x in common):return False
  p,x,q,y=apart
  if val(p*N+x)!=1 or val(q*N+y)!=2:return False
  if len(common)>3:return True
  a,b,c=common;t=add(add(a,b),c);k=key(a,b,c)
  return bool(blocked[k>>3]&(1<<(k&7)))or any(d in assignments and assignments[d]!=t for d in [axis(a,b),axis(a,c),axis(b,c)])
 if not test(derived):return None
 for k in sorted(derived):
  if test(derived-{k}):derived.remove(k)
 return sorted(derived)
def main():
 K,F=base_state();original=base_signs();q=read('45e06efcb1b0071555410dacc85189a5444df106','absolute-665319.json');blocked=raw(q,'bitmask_zlib_base64');assert h(blocked)==q['bitmask_sha256']
 cases=json.loads(Path('direct-first-coordinates.json').read_text())['physical_verification'];out=[]
 for c in cases:
  result=strip(c,K,F,original,blocked)
  if result is not None:out.append([c['id'],result])
 print(json.dumps({'cases':len(cases),'unconditionally_replayed':out}))
if __name__=='__main__':main()
