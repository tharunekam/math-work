"""Generate the positive *sum* chamber of the certified ordinary rank-11 group."""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
import json,hashlib,sys
here=Path(__file__).resolve().parent
owner=here.parents[1]/'w14_constructive/rank11'
sys.path.insert(0,str(owner))
from fermat_vectors import gp_matrix
from fermat_basis import get,linear,mul,add,d
arg=Path(sys.argv[1]);dest=Path(sys.argv[2])
U,M=[gp_matrix(s) for s in (owner/'fermat_reduction.log').read_text().splitlines()]
K,tors,pts=get();base=[linear(pts,list(U[:,i])) for i in range(11)]
@lru_cache(None)
def part(start,v):
 z=None
 for i,n in enumerate(v,start):
  if n:z=add(z,mul(base[i],n))
 return z
out=[];total=0
for line in arg.read_text().splitlines():
 v=tuple(json.loads(line));p=add(part(0,v[:5]),part(5,v[5:]));X,Y=p;total+=1
 if abs(Y)>=36*d:continue
 a=(36*d-abs(Y))/(6*X);b=(36*d+abs(Y))/(6*X)
 assert 0<a<b and a**3+b**3==d
 out.append((a,b))
assert len(set(out))==len(out)
out.sort(key=lambda ab:max(k for f in ab for k in (f.numerator,f.denominator)))
with dest.open('w') as f:
 for a,b in out:print(a.numerator,a.denominator,b.numerator,b.denominator,file=f)
log={'d':d,'unsigned_vectors':total,'unordered_positive_sum_pairs':len(out),'vectors_sha256':hashlib.sha256(arg.read_bytes()).hexdigest(),'positive_rows_sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'first_rows':[[str(a),str(b)] for a,b in out[:10]]}
(here/'rank22_rows.json').write_text(json.dumps(log,indent=2)+'\n')
print(log)
