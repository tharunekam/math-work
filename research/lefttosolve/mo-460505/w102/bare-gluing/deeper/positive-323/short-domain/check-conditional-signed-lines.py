"""Test distinct conditional nonzero line orbits on the bare root, and replay any unconditional elementary obstructions."""
import argparse
import ctypes
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
import json
from pathlib import Path
import sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('geometry',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
from short_census import classify,CHECKER_SHA256
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--checker',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 spec=g.load(H/'conditional-self-lines.json');corpus=g.load(H/'direct-census.json');D=g.relations.geometry(corpus['sample_record'])
 g.check(sha256(a.checker.read_bytes()).hexdigest()==CHECKER_SHA256,'unrecognized checker')
 lib=ctypes.CDLL(str(a.checker.resolve()));cases=[];seen=set()
 requested=[(min(r['arms']),r['t'],'non-P1') for r in spec['implications'] if r['t']]+[(423,2184,'P1'),(1244,109,'P1'),(127,765,'P1')]
 for d,t,source in requested:
  T=[0,d,g.sub(t,d)];arms=sorted(g.relations.differences(T));key=(min(arms),t)
  g.check(key not in seen and len(arms)==6 and all(r not in D for r in arms),'duplicate or pre-fixed orbit');seen.add(key)
  table=D|{r:t for r in arms};buf=(ctypes.c_short*2187)(*(table.get(i,-1) for i in range(2187)));witness=(ctypes.c_int*3)()
  status=lib.check_partial(buf,witness);g.check(status in (0,1,2),'invalid checker status')
  evidence=None if status==0 else classify(table,witness,status)
  if evidence:
   seed=evidence['seed'];g.relations.noncollinear(seed,table)
   points=g.relations.add_joins(seed,evidence['joins'],table)
   g.check(len(points)==evidence['size'],'marked count mismatch')
   if status==1:g.check(len(points)==28,'no overfull plane')
   else:
    g.check(3<len(points)<27 and all(g.sub(x,y) in table and g.sub(table[g.sub(x,y)],g.add(x,y)) in points for x,y in combinations(points,2)),'not a full small closed hull')
  cases.append({'source':source,'tested_d':d,'total':t,'prospective_triple':T,'six_signed_arms':arms,'direct_status':status,'physical_proof':evidence})
 out={'sample':323,'bare_signed_directions':len(D),'single_maximal_extra_line_per_case':True,'canonical_checker_sha256':CHECKER_SHA256,'zero_status_means':'this direct necessary check found no contradiction','records':cases}
 a.output.write_text(json.dumps(out,separators=(',',':'))+'\n');print([(r['tested_d'],r['total'],r['direct_status']) for r in cases]);print('independently replayed positives',sum(bool(r['physical_proof']) for r in cases))
if __name__=='__main__':main()
