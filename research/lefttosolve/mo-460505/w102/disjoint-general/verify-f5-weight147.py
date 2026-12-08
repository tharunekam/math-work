from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb
p,t,w=5,91,147
K=2*t-w+1
pairs=list(combinations_with_replacement(range(1,p),2))
certs={
(36,36,36,39):[0,0,0,0,0,0,1,2,-1,-2],
(36,36,37,38):[0,0,0,0,0,0,1,2,-1,-2],
(36,36,38,37):[2,0,-1,0,0,0,0,0,0,0],
(36,37,37,37):[2,-1,-1,0,2,0,-1,2,-1,2],
(36,37,38,36):[2,1,-1,0,-2,0,-1,-2,1,2]}
seen=set(); total=0
for N in product(range(K,w-3*K+1),repeat=4):
 if sum(N)!=w:continue
 total+=1
 canon=min(tuple(N[(a*i)%5-1] for i in range(1,5)) for a in range(1,5))
 assert canon in certs
 seen.add(canon)
assert seen==certs.keys()
print('ordered histograms',total,'orbits',len(seen))
for N,y in certs.items():
 b=[comb(N[a-1],2) if a==b else N[a-1]*N[b-1] for a,b in pairs]
 dot=sum(x*z for x,z in zip(y,b)); assert dot<0
 n=0
 for h in (2,3):
  for L in combinations_with_replacement(range(1,p),h):
   c=-sum(L)%5
   if c and N[c-1]<K+h-1+L.count(c):continue
   coeff=Counter(tuple(sorted(q)) for q in combinations(L,2))
   assert sum(y[i]*coeff[q] for i,q in enumerate(pairs))>=0
   n+=1
 print(N,'allowed',n,'dual',dot)
