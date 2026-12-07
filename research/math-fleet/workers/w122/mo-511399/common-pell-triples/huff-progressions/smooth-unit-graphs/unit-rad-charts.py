import itertools,math,sys,json
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
def primes(h):
 p=2;out=[]
 while p*p<=h:
  if h%p==0:
   out.append(p)
   while h%p==0:h//=p
  p+=1
 if h>1:out.append(h)
 return out
def kernel(n,ps):
 k=1
 for p in ps:
  while n%(p*p)==0:n//=p*p
  if n%p==0:k*=p;n//=p
 assert n==1
 return k
def run(H):
 nabc={1000:354,10000:2362,100000:13902,1000000:79125,10000000:432408}[H]
 data=set(tuple(map(int,l.split())) for l in open(f'all-rad-{H}.tsv'))
 assert len(data)==nabc
 for h,a,b in data:
  assert a<=b and math.gcd(a,b)==1 and math.prod(primes(h))==h
  v=a*b*(a+b)
  for p in primes(h):
   assert v%p==0
   while v%p==0:v//=p
  assert v==1
 squarefree=bytearray([1])*(H+1)
 for i in range(2,math.isqrt(H)+1):squarefree[i*i::i*i]=bytes(H//(i*i))
 by_key=defaultdict(list);uniq=set();valid=0
 for line in open(f'unit-radedges-{H}.tsv'):
  h,a,b,c,d=map(int,line.split());L=F(a,b);z=F(c,d)
  R=L*(1+z)/(z*(z-L))
  if R<1:continue
  S=z*(1+z)/(z-L);ps=primes(h)
  assert S>1 and (S-1)**2*R==L*(1+R)**2*S
  k=kernel(R.numerator*R.denominator,ps);v=kernel(S.numerator*S.denominator,ps)
  by_key[(L,k,v)].append((h,z,R*z));valid+=1
 sets=Counter();rich=Counter();models={};loo=0;maxproper=0;exam=0;orig=0;distinct=Counter()
 for (L,k,v),rc in by_key.items():
  if sum(z!=zp for h,z,zp in rc)<3:continue
  opts=defaultdict(list)
  for ii,(h,z,zp) in enumerate(rc):
   for t in range(h,H+1,h):
    if squarefree[t]:opts[t].append(ii)
  seen=set()
  for h,row in opts.items():
   proper=sum(rc[i][1]!=rc[i][2] for i in row);maxproper=max(maxproper,proper)
   if proper<3:continue
   sets[proper]+=1;id=tuple(row)
   if id in seen:continue
   seen.add(id);distinct[proper]+=1;exam+=1
   coords={1+x for i in row for x in rc[i][1:]};roots=(F(0),F(1),1+L)
   for O in coords:
    aa=[1/(O-t) for t in roots];den=math.lcm(*(x.denominator for x in aa));A=[int(den*x) for x in aa];g=math.gcd(*A);slope=F(den,g);abc=tuple(x//g for x in A);marks=[]
    for X in coords:
     x=(X-O)/slope
     if x.denominator!=1 or x<=0:continue
     x=int(x);Y=math.prod(1+a*x for a in abc);y=math.isqrt(Y);assert y*y==Y;marks.append((x,y))
    orig+=1;rich[len(marks)]+=1
    if len(marks)>=3:models[abc]=sorted(set(models.get(abc,[])).union(marks))
 result={'radical_bound':H,'abc_count':len(data),'rows':valid,'global_kernel_systems':len(by_key),'three_orbit_minimum':3,'max_proper':maxproper,'three_plus_systems_count_with_multiplicity':dict(sorted(sets.items())),'distinct_systems':dict(sorted(distinct.items())),'origins':orig,'positive_counts':dict(sorted(rich.items())),'models_with_three':[[a,m] for a,m in sorted(models.items())]}
 print(json.dumps({k:v for k,v in result.items() if k!='models_with_three'}),flush=True)
 Path(f'unit-radresult-{H}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
