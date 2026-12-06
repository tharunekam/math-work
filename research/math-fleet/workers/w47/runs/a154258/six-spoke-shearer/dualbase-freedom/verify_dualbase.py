"""Exact two-base singleton freedom; standard library only."""
from collections import defaultdict
from itertools import product

def luc(n):
 a,b=2,1
 for _ in range(n): a,b=b,a+b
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

def masks(q,bases,p):
 f=[0,1]
 for _ in range(6*q):f.append((f[-1]+f[-2])%p)
 assert next(k for k in range(1,6*q+1) if f[k:k+2]==[0,1]) in (2*q,6*q)
 rows=defaultdict(lambda:[0,0])
 for k,tb in enumerate(bases):
  for s0 in (2,4):
   for s in range(s0,6*q,6):
    for t in range(tb,6*q,6):
     rows[(f[s]+f[t]**2)%p][k]|=1<<(t%q)
 raw=set(map(tuple,rows.values()))|{(0,0)}
 def le(x,y):return not any(a&~b for a,b in zip(x,y))
 maximal=[]
 for x in sorted(raw,key=lambda x:(-sum(a.bit_count() for a in x),x)):
  if not any(le(x,y) for y in maximal):maximal.append(x)
 assert all(any(le(x,y) for y in maximal) for x in raw)
 return maximal

for q,bases,expected in [(7,(0,3),2),(19,(0,3),13),(23,(0,3),2),(7,(1,4),2),(13,(1,4),4),(7,(2,5),2),(13,(2,5),4)]:
 L=luc(q);P=sorted(set(factors(L)+factors(L*L+3))-{2});G=[masks(q,bases,p) for p in P];M=(1<<q)-1
 if q==23:
  # Sum of individual maximum mask-union volumes <=44 < 46.
  bound=sum(max(a.bit_count()+b.bit_count() for a,b in g) for g in G)
  assert bound==44 and 2*q-bound==expected
  print(q,bases,P,[len(g) for g in G],'volume_bound',bound,'minimum_free_at_least',expected)
  continue
 count=0;minimum=2*q;both=0
 for choice in product(*G):
  a=b=0
  for x,y in choice:a|=x;b|=y
  count+=1;minimum=min(minimum,2*q-a.bit_count()-b.bit_count());both+=(a==M and b==M)
 assert both==0 and minimum==expected
 print(q,bases,P,[len(g) for g in G],'products',count,'minimum_free',minimum)
print('PASS: 7 dual-base singleton freedom constraints')
