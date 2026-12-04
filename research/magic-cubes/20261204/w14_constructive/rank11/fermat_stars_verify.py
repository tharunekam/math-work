from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import json,sys
from fermat_basis import rc,d
from weighted_completion_verify import verify
hh=Path(__file__).resolve().parent
def run(pts,out):
 rows=[tuple(F(int(s[2*i]),int(s[2*i+1])) for i in range(2)) for s in (l.split() for l in Path(pts).read_text().splitlines()[1:])]
 counts=[0]*4
 for line in (hh/out).read_text().splitlines():
  kind,*ns=line.split();i,*js=map(int,ns);v=rows[i][1]**3/d;bs=[rows[j][1]**3/d for j in js]
  qs=[rc((bs[0]-v)/(b-v)) for b in bs];counts[0]+=1
  if None in qs:continue
  counts[1]+=1
  root=[[q*rc(z) for q,z in zip(qs,zs)] for zs in ([F(1)]*len(js),[b/v for b in bs],[(1-b)/(1-v) for b in bs])]
  if min(sum(root,[]))<=0 or len(set(sum(root,[])))!=3*len(js):continue
  counts[2]+=1;print(kind,'positive distinct projective columns',i,js,flush=True)
  if kind=='triple':
   data={'kind':'additive_roots','roots':[[str(x) for x in r] for r in root]}
   print('FULL VERIFIED WITNESS',verify(data),flush=True);(hh/'verified_witness.json').write_text(json.dumps(data)+'\n');counts[3]+=1
 print('local, exact, positive distinct, verified full counts',counts)
if __name__=='__main__':run(*sys.argv[1:])
