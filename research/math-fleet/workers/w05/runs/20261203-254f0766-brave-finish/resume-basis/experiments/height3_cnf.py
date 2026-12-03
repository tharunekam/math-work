"""Encode the universal aligned h=3 finite-window relaxation as DIMACS CNF."""
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import sys,tempfile,shutil

def generate(s,w,path):
 protected=sorted({sum(c) for j in range(3) for c in combinations([1<<i for i in range(s)],j)})
 residual=sorted({sum(c) for j in range(3) for c in combinations_with_replacement([1<<i for i in range(s+1)],j)})
 ctr=sorted({t-e for t in range(w) for e in residual}); ix={c:i+1 for i,c in enumerate(ctr)}
 # Forbid each pair of centers with a shared protected shift. Use a sequential
 # at-most-one constraint per protected image; avoids an enormous dense graph.
 by={}
 for c in ctr:
  for p in protected:by.setdefault(c+p,[]).append(ix[c])
 sz=len(ctr);ncl=0
 with tempfile.TemporaryFile('w+b') as out:
  def emit(v):
   nonlocal ncl
   out.write((' '.join(map(str,v))+' 0\n').encode());ncl+=1
  for t in range(w):emit([ix[t-e] for e in residual])
  for row in by.values():
   if len(row)<2:continue
   if len(row)<=5:
    for a,b in combinations(row,2):emit([-a,-b])
   else:
    tag=0
    for i,x in enumerate(row):
     if tag:emit([-x,-tag])
     if i+1<len(row):
      sz+=1;emit([-x,sz])
      if tag:emit([-tag,sz])
      tag=sz
  out.seek(0)
  with open(path,'wb') as f:
   f.write((f'p cnf {sz} {ncl}\n').encode());shutil.copyfileobj(out,f)
 print(f's={s} W={w} centers={len(ctr)} vars={sz} clauses={ncl}',flush=True)
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
