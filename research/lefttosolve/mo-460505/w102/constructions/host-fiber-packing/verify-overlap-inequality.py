from itertools import product
from collections import Counter
P=list(product(range(3),repeat=3));D=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)];ix={p:i for i,p in enumerate(P)}
L=lambda d: sorted({sum(1<<ix[tuple((p[i]+a*d[i])%3 for i in range(3))] for a in range(3)) for p in P})
allL=sum([L(d) for d in P[1:] if next(a for a in d if a)!=2],[])
for m in (2,3,4):
 ls=sum([L(d) for d in D[:m]],[]);fixed=[next(l for l in L(d) if l&1) for d in D[:2]];used=fixed[0]|fixed[1];opts=[l for l in ls if l not in fixed and not(l&(used^1))]
 conflict=[0]*27
 for l in ls:
  for p in range(27):
   if l>>p&1:conflict[p]|=l^(1<<p)
 hist=Counter();nodes=0;ex=[]
 def visit(i,used,short,sel):
  global nodes
  nodes+=1
  if i==len(opts):
   
   if not all(any(l in L(d) for l in sel) for d in D[:m]):return
   o=short.bit_count();e=sum(sum(l>>p&1 for l in sel)-1 for p in range(27) if short>>p&1);assert 3*len(sel)+2*e-o<=29;assert m>3 or 3*len(sel)+2*e-o<=27;assert m>2 or e==o;hist[(len(sel),e,e+o,o)]+=1
   if not ex:ex.extend(sel)
   return
  
  l=opts[i];visit(i+1,used,short,sel)
  overlap=l&used;new=overlap&~short
  if new.bit_count()>1:return
  if new and conflict[new.bit_length()-1]&short:return
  S=short|new
  if new and any((q&S).bit_count()>2 for q in allL if q&new):return
  visit(i+1,used|l,S,sel+[l])
 visit(0,used,1,fixed)
 print("directions",m,"options",len(opts),"DFS nodes",nodes)
 for k,v in sorted(hist.items()):print(*k,":",v)
