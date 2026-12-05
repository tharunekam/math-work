from pathlib import Path
import sys,random,json
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"checks"))
from flips import equations
from tetrahedra import load_tables

def run(m):
  bs,_,third,_=load_tables((Path(__file__).resolve().parent.parent/('model'+m)/'model'))
  eq=list(equations(bs,third)); rows=[a for a,b,t in eq]; rhs=[b for a,b,t in eq]
  supports=[sum(1<<b for b in t['planes']) for a,b,t in eq]
  by={}
  for i,v in enumerate(rows):by.setdefault(v,[]).append(i)
  known=set()
  for i in range(len(eq)):
   for j in range(i):
    for k in by.get(rows[i]^rows[j],()):
     if k<j and rhs[i]^rhs[j]^rhs[k]: known.add((k,j,i))
  for ids in by.values():
   for i,j in combinations(ids,2):
    if rhs[i]!=rhs[j]:known.add((i,j))
  rng=random.Random(87247)
  def sup(ids):
   q=0
   for i in ids:q|=supports[i]
   return q
  def gaussian(ids):
   out=set();piv={};ids=ids.copy();rng.shuffle(ids)
   for i in ids:
    v,k,t=rows[i],rhs[i],1<<i
    while v:
     j=v.bit_length()-1
     if j not in piv:piv[j]=v,k,t;break
     u,b,proof=piv[j];v^=u;k^=b;t^=proof
    if not v and k and t.bit_count()<=32:
     code=[]
     while t:
      b=t&-t; t^=b; code.append(b.bit_length()-1)
     out.add(tuple(code))
   return out
  for _ in range(60):known.update(gaussian(list(range(len(eq)))))
  best=[]
  for k in range(110):
   sel=[];used=0;active=[(c,sup(c)) for c in known if len(c)<=14]
   while active:
    rng.shuffle(active);active.sort(key=lambda v:v[1].bit_count()+rng.random()*4);c,g=active[0];sel.append(c);used|=g
    active=[(c,s) for c,s in active if not s&used]
   for _ in range(6):
    unused=[i for i,s in enumerate(supports) if not used&s];new=gaussian(unused)
    if not new:break
    known.update(new);c=min(new,key=lambda c:sup(c).bit_count()+rng.random()*3);sel.append(c);used|=sup(c)
   if len(sel)>len(best):best=sel.copy()
  conflicts=[]
  for c in best:
   rr=b=0
   for j in c:rr^=rows[j];b^=rhs[j]
   assert rr==0 and b==1
   conflicts.append([{'variables':[j for j in range(6*len(bs)) if rows[i]>>j&1],'rhs':rhs[i],**eq[i][2]} for i in c])
  Path(m+'-cores.json').write_text(json.dumps({'model':m,'total_equations':len(eq),'disjoint_xor_cores':conflicts},separators=(',',':'))+'\n')
  print(m,len(known),len(best),list(map(len,best)),flush=True)
if __name__=='__main__':
 for m in sys.argv[1:]:run(m)
