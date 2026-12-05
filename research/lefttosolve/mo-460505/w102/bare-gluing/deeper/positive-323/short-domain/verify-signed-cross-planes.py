"""Verify each implied or impossible signed line using distinct translated coplanar sets under one signed hypothesis."""
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
import argparse,sys,zlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('g',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g);N=2187
def load(n):return g.load(H/n)
def assign(table,d,t):
 T=[0,d,g.sub(t,d)]
 for r in g.relations.differences(T):g.check(table.setdefault(r,t)==t,'invalid signed assumption')
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--groups',type=Path,required=True);p.add_argument('--states',type=Path,required=True);a=p.parse_args()
 raw=a.groups.read_bytes();states=a.states.read_bytes();g.check(sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93' and sha256(states).hexdigest()=='69b86f263a01d1db3854b20d0bc35647de6222f4ab3f092cd10d8ff22c49bf9a','wrong already checked incidence tables')
 K=array('I');K.frombytes(raw)
 if sys.byteorder!='little':K.byteswap()
 corpus=load('direct-census.json');F=g.checked_rows(corpus,load('bare-unconditional-merged-planes.json'),load('nonvector-fragments.json'));native=g.relations.geometry(corpus['sample_record'])
 evidence=load('signed-cross-plane-implications.json')['evidence'];mask_docs=[load(n+'-forbidden-sums.json') for n in ('nonvector','bose','pencil','symmetric','implication','conditional')];mask_docs.append(load('peer-singleton-delta.json'));masks=[]
 for m in mask_docs:
  v=zlib.decompress(b64decode(m['bitmask_zlib_base64']));g.check(sha256(v).hexdigest()==m['bitmask_sha256'],'corrupt source');masks.append(v)
 other=set()
 for d,t in ((786,350),(127,765)):
  for u in g.relations.differences([0,d,g.sub(t,d)]):other.add((min(u,g.neg[u]),t))
 for e in load('bare-unconditional-merged-planes.json')['facts']:
  for u in e['required_signed_differences']:other.add((min(u,g.neg[u]),e['possible_line_sum']))
 ns=set(mask_docs[0]['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
 outcomes=[]
 for e in evidence:
  d0,t0=e['initial_line'];D=dict(native);assign(D,d0,t0);implied=set()
  def member(f,x):
   c=K[f*N+x]
   return states[c]==1 or c in implied
  for j in e['positive_joins']:
   f=j['f'];x,y=j['pair'];z=j['point'];c=j['class_id']
   g.check(x!=y and member(f,x) and member(f,y) and D[g.sub(x,y)]==g.add(x,g.add(y,z)) and c==K[f*N+z],'unproved positive join')
   implied.add(c)
  rel=e['shared_geometry'];f,s,o=rel['f'],rel['g'],rel['shift'];T=rel['common'];S={g.add(x,o)for x in F[s][1]}
  g.check(f!=2 and s!=2 and len(T)==len(set(T))==3 and set(T)<=S and all(member(f,x) for x in T),'intersection unsupported')
  mode,x=rel['separation']
  if mode=='left_point':g.check(member(f,x) and states[K[s*N+g.sub(x,o)]]==2,'first plane may coincide')
  elif mode=='right_point':g.check(x in S and states[K[f*N+x]]==2,'second plane may coincide')
  elif mode=='nonshort_translate':g.check(f==s and x==min(o,g.neg[o]) and x in ns and g.rank_lower_bound(F[f][1]),'unproved translate separation')
  else:raise ValueError('unknown separation')
  t=g.relations.defect(T);arms=sorted({min(g.sub(x,y),g.sub(y,x)) for x,y in combinations(T,2)})
  g.check(t==rel['total'] and arms==rel['arms'],'implied orbit differs')
  no=any((q in D and D[q]!=t) or (not t and q in ns) or (q,t) in other or any(m[(q*N+t)//8]&(1<<((q*N+t)%8)) for m in masks) for q in arms)
  g.check(no==(e['outcome']=='known_nonlinearity'),'terminal evidence differs')
  outcomes.append((e['initial_line'],e['outcome'],[arms[0],t]))
 print('Verified',len(outcomes),'individual signed implications or exclusions:',outcomes)
if __name__=='__main__':main()
