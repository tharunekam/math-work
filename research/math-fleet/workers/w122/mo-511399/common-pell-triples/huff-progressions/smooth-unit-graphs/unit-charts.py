import sys,math,json
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
counts=[1,4,17,63,190,545,1433,3649,8828,20015,44641,95358,199081,412791,839638,1663449]
def kernel(n,ps):
 k=1
 for p in ps:
  flag=False
  while n%p==0:flag=not flag;n//=p
  if flag:k*=p
 return k if n==1 else 0
def calc(n):
 ps=primes[:n];counts0=counts[n-1]
 source=set(tuple(map(int,l.split())) for l in open(f'unit-abc-{n}.tsv'))
 assert len(source)==counts0 and all(0<a<=b and math.gcd(a,b)==1 and kernel(a*b*(a+b),ps) for a,b in source)
 groups=defaultdict(list);edges=0
 for line in open(f'unit-edges-{n}.tsv'):
  a,b,c,d=map(int,line.split());L=F(a,b);z=F(c,d)
  if not kernel(c*b-a*d,ps):continue
  R=L*(1+z)/(z*(z-L));S=z*(1+z)/(z-L)
  if R<1:continue
  k=kernel(R.numerator*R.denominator,ps);v=kernel(S.numerator*S.denominator,ps)
  assert k and v and S>1 and (S-1)**2*R==L*(R+1)**2*S
  groups[L,k,v].append((R,S));edges+=1
 hist=Counter();chartHist=Counter();models={};proper=Counter();datum=[]
 for (L,k,v),rs in groups.items():
  assert len(rs)==len(set(rs))
  hist[len(rs)]+=1;proper[sum(R>1 for R,S in rs)]+=1
  roots=(F(0),F(1),1+L);coords=set()
  for R,S in rs:
   y=(S-1)/(R+1);coords.update((1+y,1+R*y))
  for o in sorted(coords):
   assert o>roots[-1];abc0=[1/(o-t) for t in roots]
   den=math.lcm(*(r.denominator for r in abc0))
   A=[int(r*den) for r in abc0];g=math.gcd(*A);abc=tuple(r//g for r in A)
   slope=F(den,g)
   assert all(F(a)==slope/(o-t) for a,t in zip(abc,roots))
   marks=[]
   for point in sorted(coords):
    x=(point-o)/slope
    if x.denominator==1 and x>0:
     x=int(x);prod=math.prod(1+a*x for a in abc);y=math.isqrt(prod);assert y*y==prod
     marks.append([x,y])
   chartHist[len(marks)]+=1
   if marks:
    val=tuple(tuple(t) for t in marks)
    if abc in models:assert models[abc]==val
    models[abc]=val
  if len(rs)>=5:datum.append([str(L),k,v,[(str(X),str(Y)) for X,Y in rs]])
 R={'prime_count':n,'abc_count':len(source),'slope_count':2*counts0-1,'rows':edges,'systems':len(groups),'orbit_counts':dict(sorted(hist.items())),'proper_counts':dict(sorted(proper.items())),'named_origin_counts':dict(sorted(chartHist.items())),'distinct_marked_models':len(models),'mark_counts':dict(sorted(Counter(map(len,models.values())).items())),'max_examples':[[abc,marks] for abc,marks in sorted(models.items()) if len(marks)>=3],'rich_systems':datum}
 Path(f'unit-result-{n}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
 print(n,edges,len(groups),hist,chartHist,Counter(map(len,models.values())),flush=True)
if __name__=='__main__':calc(int(sys.argv[1]))
