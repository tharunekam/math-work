from thirteen_shared_exchanges import records, coefficient_matrix, edges, triangles, incidence
from collections import Counter

def all_borders():
 for E,T,D in records("order12-scope9-edges.receipt"):
  for e in edges:
   if e in E or any((t&e)==e for t in T): continue
   for t in triangles:
    if (t&e)==e: yield E+[e], T+[t],5
  for t in triangles:
   if t in T or any((e&t)==e for e in E):continue
   for e in edges:
    if (t&e)==e:yield E+[e],T+[t],5

def audit(E,T,D):
 C=coefficient_matrix(E,T,D); errors=[0,0]
 for swap in (0,1):
  source=edges if swap else triangles;old=E if swap else T
  for face in source:
   if face in old:continue
   v=[incidence(face,t) for t in T] if swap else [incidence(e,face) for e in E]
   nonzero=[(i,x) for i,x in enumerate(v) if x]
   vals=[abs(sum((C[i][j] if swap else C[j][i])*x for i,x in nonzero)) for j in range(13)]
   if 1 not in vals and any(x%D for x in vals): errors[swap]+=1
 return tuple(errors)
seen=set()
for name,ls in [("nonsparse",records("order13-scope9-edges.receipt")),("row_or_column_borders",all_borders())]:
 hist=Counter()
 for E,T,D in ls:
  key=(tuple(sorted(E)),tuple(sorted(T)))
  if key in seen:continue
  seen.add(key);b=audit(E,T,D);hist[b]+=1
  if b!=(0,0) and hist[b]==1:print("exception",b,E,T)
 print(name,sorted(hist.items()),flush=True)
