from central5_probe import E,T,F,norm,product,permutations,combinations,np
from functools import lru_cache
import math,collections
basis=[tuple(int(i==j) for i in range(5)) for j in range(5)]
signed=[v for v in product((-1,0,1),repeat=5) if sum(c!=0 for c in v)==3]
unsigned=[v for v in signed if next(x for x in v if x)==1]
fulls=[tuple(2*x-1 for x in basis[4]),*[tuple(v) for v in F]]
def hlist():
 H={norm(tuple(a*b for a,b in zip(p,s))) for q in [(0,0,1,1,2),(0,1,1,2,2),(1,1,1,1,2)] for p in set(permutations(q)) for s in product((-1,1),repeat=5)}
 return sorted(h for h in H if min(sum(h[i:]) for i in range(5))<0<max(sum(h[i:]) for i in range(5)))
def menu(h):
 piv=next(i for i,a in enumerate(h) if a)
 def image(v):
  a=tuple(h[piv]*x-v[piv]*y for x,y in zip(v,h));return max(a,tuple(-x for x in a))
 classes=collections.defaultdict(list)
 for v in unsigned:classes[image(v)].append(v)
 unitimgs={image(e) for e in basis}
 Eout=[]
 for key,forms in classes.items():
  if key in unitimgs or not any(key):continue
  common=set(range(5))
  for v in forms:common&={i for i,x in enumerate(v) if x}
  assert common
  t=min(common);v=forms[0]
  if len(forms)==1:
   k=max(i for i,x in enumerate(v) if x)
   if v[k]!=-1 or any(x<0 for x in v[:k]):continue
  Eout.append((v,t,'multi' if len(forms)>1 else 'tri',tuple(forms)))
 for v in fulls:
  if image(v) not in classes and image(v) not in unitimgs:
   Eout.append((v,0,'full',()))
 return Eout

def main():
 H=hlist()
 for h in H:
  m=menu(h)
  print(h,collections.Counter(item[2] for item in m))
if __name__=='__main__':main()
