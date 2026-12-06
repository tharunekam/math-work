from collections import defaultdict
from math import prod
from itertools import product

def luc(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a

def factors(n):
 p=2;out=[]
 while p*p<=n:
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
  p+=1 if p==2 else 2
 if n>1:out.append(n)
 return out

def rows(q,bases,p):
 f=[0,1]
 for _ in range(6*q):f.append((f[-1]+f[-2])%p)
 assert next(k for k in range(1,6*q+1) if f[k:k+2]==[0,1]) in (2*q,6*q)
 T=defaultdict(lambda:[0]*4)
 for j,tb in enumerate(bases):
  for k,sb in enumerate((2,4)):
   for s in range(sb,6*q,6):
    for t in range(tb,6*q,6):
     v=(f[s]+f[t]**2)%p;bit=1<<(t%q)
     assert not T[v][2*j+k]&bit
     T[v][2*j+k]|=bit
 raw=set(map(tuple,T.values()))|{(0,)*4}
 def le(x,y):return all(not(a&~b) for a,b in zip(x,y))
 G=[]
 for x in sorted(raw,key=lambda x:(-sum(a.bit_count() for a in x),x)):
  if not any(le(x,y) for y in G):G.append(x)
 assert all(any(le(x,y) for y in G) for x in raw)
 return G

if __name__=='__main__':
 import json
 cases=[]
 for bases,Qs in [((0,3),(7,13,19,23,29)),((1,4),(7,13,29)),((2,5),(7,13,29))]:
  for q in Qs:
   L=luc(q);P=sorted(set(factors(L)+factors(L*L+3))-{2});G=sorted([rows(q,bases,p) for p in P],key=len)
   print(q,bases,P,list(map(len,G)),prod(map(len,G)),flush=True)
   cases.append(dict(q=q,bases=bases,primes=P,groups=G))
 with open('orientation-groups.json','w') as f:json.dump(cases,f)
 with open('orientation-groups.txt','w') as f:
  print(len(cases),file=f)
  for c in cases:
   print(c['q'],*c['bases'],len(c['groups']),file=f)
   for g in c['groups']:
    print(len(g),file=f)
    for r in g:print(*r,file=f)
