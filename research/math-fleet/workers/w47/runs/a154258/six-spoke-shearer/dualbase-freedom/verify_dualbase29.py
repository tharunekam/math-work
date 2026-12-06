"""q=29 simultaneous two-base singleton freedom. Standard library."""
from collections import defaultdict
from functools import lru_cache

def luc(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a
def factors(n):
 out=[];p=2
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
 T=defaultdict(lambda:[0,0])
 for j,tb in enumerate(bases):
  for sb in (2,4):
   for s in range(sb,6*q,6):
    for t in range(tb,6*q,6):T[(f[s]+f[t]**2)%p][j]|=1<<(t%q)
 raw=set(map(tuple,T.values()))|{(0,0)}
 def le(x,y):return not any(a&~b for a,b in zip(x,y))
 G=[x for x in raw if not any(x!=y and le(x,y) for y in raw)]
 assert all(any(le(x,y) for y in G) for x in raw)
 return sorted(G)
q=29;L=luc(q);P=sorted(set(factors(L)+factors(L*L+3))-{2})
M=(1<<q)-1
for bases in ((0,3),(1,4),(2,5)):
 G=sorted([rows(q,bases,p) for p in P],key=len)
 @lru_cache(None)
 def can_cover(i,a,b):
  if a==b==M:return True
  if i==len(G):return False
  need=(M^a).bit_count()+(M^b).bit_count()
  if need>sum(max((x&~a).bit_count()+(y&~b).bit_count() for x,y in g) for g in G[i:]):return False
  return any(can_cover(i+1,a|x,b|y) for x,y in G[i])
 assert not can_cover(0,0,0)
 print(q,bases,P,'group sizes',list(map(len,G)),'states',can_cover.cache_info().currsize,'PASS')
