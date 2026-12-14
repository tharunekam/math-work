from itertools import combinations
from collections import Counter
from math import comb,factorial,ceil
from fractions import Fraction as F
q=9;r=5;t=4
H=[tuple(map(int,s)) for s in '0125 0136 0137 0148 0238 0247 0267 0345 0346 0568 0578 1234 1258 1267 1356 1378 1457 1468 2357 2368 2456 2478 3458 3467 5678'.split()]
M=[tuple(map(int,s)) for s in '0138 0147 0156 0237 0246 0258 0345 0678 1235 1247 1268 1346 1378 1458 1567 2348 2367 2456 2578 3457 3568 4678'.split()]
P=[tuple(map(int,s)) for s in '0134 0158 0167 0235 0247 0268 0378 0456 1236 1245 1278 1357 1468 2348 2567 3467 3568 4578'.split()]
def nested(q,t,sign):
 d=[0]*t
 for i in range(t-2,-1,-1):
  n=comb(q-i,t-1-i);s=t-i
  b=ceil(F((q-i)*d[i+1],t-1-i))
  d[i]=b+(sign*n-b)%s
 return d
assert nested(q,t,-1)==[16,5,1,0] and nested(q,t,1)==[12,4,1,0]
def hist(H):
 H=set(H);c=Counter(f for h in H for f in combinations(h,3));U=comb(q,3)-len(c);D=sum(v-1 for v in c.values())
 ns=Counter(sum(f in c for f in combinations(h,3)) for h in combinations(range(q),4) if h not in H)
 bs=Counter(sum(f in H for f in combinations(h,4)) for h in combinations(range(q),5))
 return U,D,ns,bs
rates={(1,1,1,1,1):2962,(2,1,1,1):60000,(2,2,1):160000,(3,1,1):160000,(3,2):2160000}
def key(x):return tuple(sorted(filter(None,x),reverse=True))
def integ(rate,es):
 pol={0:1}
 for e in es:
  p=pol.copy()
  for v,c in pol.items():p[v+e]=p.get(v+e,0)-c
  pol=p
 return sum((F(c*rate,rate+v) for v,c in pol.items()),F(0))
def density(ns,bs):
 total=F(0)
 for k,rate in rates.items():
  x=list(k);occ=[];absent=[]
  for i in range(len(x)+1):
   y=x.copy()
   if i==len(x):y.append(1)
   else:y[i]+=1
   cs=[key([v-(l==j) for l,v in enumerate(y)]) for j in range(len(y))]
   if (4,1) in cs:continue
   cs.remove(k);e=sum(rates[c] for c in cs)
   if i==len(x):absent=[e]*(q-len(x))
   else:occ.append(e)
  mass=factorial(q)//factorial(q-len(x))
  for v in Counter(x).values():mass//=factorial(v)
  mass*=factorial(r)
  for v in x:mass//=factorial(v)
  hh={j:n*factorial(r) for j,n in ns.items()} if len(k)==r else {j:n*(r-1)*factorial(r)//2 for j,n in bs.items()} if len(k)==r-1 else {0:mass}
  total+=sum(n*integ(rate,occ+absent[j:]) for j,n in hh.items())
 return total/(q**r-q)
expected=[(12,0,52508240570186983637874005541861828500038902956370),(4,8,53340302666909910368639624862897981774613236495770),(0,16,53626432902046388638819847121739170191682352953360)]
for family,(u,d,floor) in zip([P,M,H],expected):
 U,D,ns,bs=hist(family);z=density(ns,bs);assert (U,D)==(u,d) and z*10**50//1==floor
 print(len(family),U,D,dict(ns),dict(bs),floor,'digits',len(str(z.numerator)),len(str(z.denominator)))
assert expected[-1][-1]>53294911377499741397268626069534584097203325976745
