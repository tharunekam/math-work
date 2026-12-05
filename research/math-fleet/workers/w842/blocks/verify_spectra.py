"""Reconstruct every small palette spectrum by direct enumeration of block counts."""
from pathlib import Path
import hashlib,json
here=Path(__file__).resolve().parent
limit=903
def enumerate_layouts(sizes):
 found={}
 def visit(n,room,diff,counts):
  if len(counts)==len(sizes):
   k=n*(n-1)//2-diff
   if k<=limit:found.setdefault(k,[n,*counts])
   return
  cost,deficit=sizes[len(counts)]
  for i in range(room//cost+1):
   visit(n,room-i*cost,diff+i*deficit,counts+[i])
 # For n>=47, all deficits are at most 3n and T(n)>=23n; k>=940.
 for n in range(47):visit(n,n,0,[])
 return found
three=enumerate_layouts([(4,3),(6,8),(8,21)])
four=enumerate_layouts([(4,3),(6,8),(7,14),(8,21)])
m3=[k for k in range(limit+1) if k not in three]
m4=[k for k in range(limit+1) if k not in four]
assert max(m3)==848 and max(m4)==205 and len(m4)==41
shifts=sorted({k+h for k in m4 for h in (1,2)})
assert len(shifts)==77
out={'through':limit,'largest_n_needed':46,'three':{'missing':m3,'witnesses':[[k,*three[k]] for k in sorted(three)]},'four':{'missing':m4,'witnesses':[[k,*four[k]]for k in sorted(four)]},'forbidden_shifts':shifts}
dest=here/'finite-layouts.json';dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
print('three gaps',len(m3),'four gaps',len(m4),'shifted',len(shifts),'sha256',hashlib.sha256(dest.read_bytes()).hexdigest())
