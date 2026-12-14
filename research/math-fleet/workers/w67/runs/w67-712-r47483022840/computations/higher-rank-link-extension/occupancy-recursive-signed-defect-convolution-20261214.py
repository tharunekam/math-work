from itertools import combinations
from collections import Counter
from math import factorial, lcm
from fractions import Fraction as F
q,r,t=9,5,4
H0='0125 0136 0137 0148 0238 0247 0267 0345 0346 0568 0578 1234 1258 1267 1356 1378 1457 1468 2357 2368 2456 2478 3458 3467 5678'.split()
blocks=list(combinations(range(q),t));faces=list(combinations(range(q),t-1));parents=list(combinations(range(q),t+1))
bf=[[faces.index(f) for f in combinations(b,t-1)] for b in blocks];bp=[[i for i,p in enumerate(parents) if set(b)<=set(p)] for b in blocks]
fi=[[i for i,fs in enumerate(bf) if j in fs] for j in range(len(faces))]
rates={(1,1,1,1,1):2962,(2,1,1,1):60000,(2,2,1):160000,(3,1,1):160000,(3,2):2160000}
def key(x):return tuple(sorted(filter(None,x),reverse=True))
def integ(rate,es):
 pol={0:1}
 for e in es:
  p=pol.copy()
  for v,c in pol.items():p[v+e]=p.get(v+e,0)-c
  pol=p
 return sum((F(c*rate,rate+v) for v,c in pol.items()),F(0))
def factors(k):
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
 return occ,absent
f,g=[],[];C=F(0)
for k,rate in rates.items():
 occ,absent=factors(k)
 if len(k)==r:f=[integ(rate,occ+absent[j:])*factorial(r) for j in range(t+1)]
 elif len(k)==r-1:g=[integ(rate,occ+absent[j:])*(r-1)*factorial(r)/2 for j in range(t+2)]
 else:
  mass=factorial(q)//factorial(q-len(k))
  for v in Counter(k).values():mass//=factorial(v)
  mass*=factorial(r)
  for v in k:mass//=factorial(v)
  C+=mass*integ(rate,occ+absent)
den=lcm(*(x.denominator for x in f+g));Fv=[int(x*den) for x in f];Gv=[int(x*den) for x in g]
def hist(H):
 d=[0]*len(faces);p=[0]*len(parents)
 for i in H:
  for j in bf[i]:d[j]+=1
  for j in bp[i]:p[j]+=1
 ns=Counter(sum(d[j]>0 for j in bf[i]) for i in range(len(blocks)) if i not in H);bs=Counter(p)
 return ns,bs
def score(H):
 ns,bs=hist(H);return sum(Fv[j]*n for j,n in ns.items())+sum(Gv[j]*n for j,n in bs.items())
def floor(H):return int((C+F(score(H),den))/(q**r-q)*10**50)
H=set(blocks.index(tuple(map(int,s))) for s in H0)
assert floor(H)==53626432902046388638819847121739170191682352953360
assert -f[-1]+(q-t)*(g[-1]-g[-2])<0
moves=0;trials=0
while True:
 cur=score(H);best=cur;winner=None
 for i in range(len(blocks)):
  S=H^{i};v=score(S);trials+=1
  if v>best:best=v;winner=S
 if winner is None:
  for i in sorted(H):
   for j in range(len(blocks)):
    if j in H:continue
    S=H^{i,j};v=score(S);trials+=1
    if v>best:best=v;winner=S
 if winner is None:break
 H=winner;moves+=1
 print(moves,len(H),floor(H),flush=True)
assert (trials,moves,len(H))==(7953,2,25)
assert hist(H)==(Counter({4:101}),Counter({1:101,0:14,2:10,4:1}))
assert floor(H)==53631224613696908213119659028193230059713684024802
print('FINAL',trials,moves,len(H),hist(H),floor(H),' '.join(''.join(map(str,blocks[i])) for i in sorted(H)),flush=True)

from math import comb
def profile(q,t):
 h={z:max(-z,0) for z in range(-1,q-t+1)}
 counts=[]
 for i in range(t-2,-1,-1):
  n=q-i;s=t-i;c=s-1;N=comb(n,c);dp={0:0}
  for _ in range(n):
   nxt={}
   for a,v in dp.items():
    for z,u in h.items():
     k=a+z;w=v+u
     if k not in nxt or w<nxt[k]:nxt[k]=w
   dp=nxt
  h={}
  for m in range(comb(n,s)+1):
   z=s*m-N
   if c*z not in dp:continue
   u=max(0,-z,(dp[c*z]+c-1)//c)
   if u<=N and u+z<=(q-t)*(N-u):h[z]=u
  counts.append(len(h))
 return h,counts
h,counts=profile(9,4)
assert counts==[22,57,127]
assert [(h[4*m-84],h[4*m-84]+4*m-84) for m in range(18,26)]==[(12,0),(10,2),(8,4),(6,6),(4,8),(3,11),(1,13),(0,16)]
print('conditional defect assertions passed')
