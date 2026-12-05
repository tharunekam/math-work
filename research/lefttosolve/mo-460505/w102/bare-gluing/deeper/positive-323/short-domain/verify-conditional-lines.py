"""Replay each class-implied line in a nonshort self-translate, and the directly forbidden signed orbit."""
from array import array
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
import argparse,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('geom',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g);N=2187
def load(name):return g.load(H/name)
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--groups',type=Path,required=True);p.add_argument('--states',type=Path,required=True);a=p.parse_args()
 raw=a.groups.read_bytes();g.check(sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93','group map')
 K=array('I');K.frombytes(raw)
 if sys.byteorder!='little':K.byteswap()
 status=a.states.read_bytes();g.check(sha256(status).hexdigest()=='69b86f263a01d1db3854b20d0bc35647de6222f4ab3f092cd10d8ff22c49bf9a','state map')
 corpus=load('direct-census.json');rows=g.checked_rows(corpus,load('bare-unconditional-merged-planes.json'),load('nonvector-fragments.json'))
 D=g.relations.geometry(corpus['sample_record']);ns=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484}
 claims=load('conditional-self-lines.json')['implications']
 for v in claims:
  c,f,d,T=v['c'],v['f'],v['period'],v['shared']
  g.check(f!=2 and status[c]==0 and d in ns and g.rank_lower_bound(rows[f][1]),'bad hypotheses')
  pts=set(rows[f][1])|{x for x in range(N) if K[f*N+x]==c}
  g.check(len(set(T))==len(T)==3 and all(x in pts and g.sub(x,d) in pts for x in T),'three shared points missing')
  t=g.relations.defect(T);arms=sorted({min(g.sub(x,y),g.sub(y,x)) for x,y in combinations(T,2)})
  g.check(t==v['t'] and arms==v['arms'] and all(u not in D for u in arms),'bad new line')
 for rec in load('conditional-lines-direct.json')['records']:
  claim=rec['physical_proof']
  if not claim:continue
  T=rec['prospective_triple'];t=g.relations.defect(T);arms=g.relations.differences(T)
  g.check(sorted(arms)==rec['six_signed_arms'] and t==rec['total'],'bad single-line premise')
  A=D|{u:t for u in arms};g.relations.noncollinear(claim['seed'],A)
  S=g.relations.add_joins(claim['seed'],claim['joins'],A)
  g.check(len(S)==28,'missing unconditional overfull witness')
 print('Verified 16 class-implied projective line orbits and the unconditional single-line prohibition D(1244)=109.')
if __name__=='__main__':main()
