from weighted_four import *
from itertools import combinations

def generate(src):
 seen=set();seeds=[]
 for ln in Path(src).read_text().splitlines():
  D,n,*terms=map(int,ln.split())
  if n<3:continue
  pairs=[(F(x,t),F(y,t)) for x,y,t in zip(terms[::3],terms[1::3],terms[2::3])]
  for c in combinations(pairs,3):
   c=sorted(c);order=[1,0,2];L=tuple(c[i][0] for i in order);U=tuple(c[i][1] for i in order)
   if len(set(L+U))!=6:continue
   assert all(y**3-x**3==D for x,y in zip(L,U))
   # Record scaled 3x2 matrices only once.
   s=tuple(x/L[0] for x in L+U)
   if s in seen:continue
   seen.add(s);seeds.append((D,L,U))
 return seeds
if __name__=='__main__':
 seeds=generate(sys.argv[1]); print('seeds',len(seeds),'twists',len(set(d for d,_,_ in seeds)))
 Path('weighted_positive_seeds.json').write_text(json.dumps([[D,[str(x) for x in L],[str(x) for x in U]] for D,L,U in seeds],separators=(',',':'))+'\n')
