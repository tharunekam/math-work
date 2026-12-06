"""Exact finite singleton phase theorem, independent exhaustive product verifier.
No network, third party packages, or probabilistic primality checks."""
from itertools import product
from math import isqrt
from collections import defaultdict

def luc(q):
 a,b=2,1
 for _ in range(q):a,b=b,a+b
 return a

def factor(n):
 a=[];p=2
 while p*p<=n:
  while n%p==0:a.append(p);n//=p
  p+=1 if p==2 else 2
 if n>1:a.append(n)
 return a

def table(q,tbase,p):
 f=[0,1]
 for _ in range(6*q):f.append((f[-1]+f[-2])%p)
 assert next(k for k in range(1,6*q+1) if f[k:k+2]==[0,1]) in (2*q,6*q)
 T=defaultdict(lambda:[[0,0] for _ in range(q)])
 for si,sbase in enumerate((2,4)):
  for s in range(sbase,6*q,6):
   for t in range(tbase,6*q,6):
    T[(f[s]+f[t]*f[t])%p][t%q][si]|=1<<(s%q)
 return T

def masks(T,q,phase):
 raw={(0,0)}
 for cells in T.values():
  A=B=0
  for j,(x,y) in enumerate(cells):
   if phase:x,y=y,x
   if x or y.bit_count()>=2:A|=1<<j
   elif y:B|=1<<j
  raw.add((A,B))
 def le(x,y):
  a,b=x;c,d=y
  return not (a&~c or b&~(c|d))
 maximal=[x for x in raw if not any(x!=y and le(x,y) for y in raw)]
 assert all(any(le(x,y) for y in maximal) for x in raw)
 return sorted(maximal)

for q,bases in ((23,(0,3)),(13,(1,2,4,5))):
 pset=sorted(set(factor(luc(q))+factor(luc(q)**2+3))-{2})
 for tbase in bases:
  G=[masks(table(q,tbase,p),q,0) for p in pset];total=0
  for choice in product(*G):
   A=B=0
   for a,b in choice:
    A|=a|(B&b);B=(B|b)&~A
   assert A != (1<<q)-1
   total+=1
  print('one-sided exact',q,tbase,'prime factors',pset,'maximal sizes',[len(g) for g in G],'cases',total)

# Direct witnesses: no t digit leaves phase "phase" untouched with at most
# one removed value in the opposite phase. Union actual s values, not counts.
examples=[
 (7,0,0,{29:9,211:13}),(7,0,1,{29:9,211:45}),
 (13,0,0,{521:420,859:353,79:49}),(13,0,1,{521:420,859:50,79:15}),
 (23,0,1,{1485571:958021,461:55,139:85,691:617}),
 (29,0,0,{19489:3901,947104099:885801812,59:20,349:297}),
 (29,0,1,{19489:3901,947104099:904887141,59:56,349:56}),
 (7,2,0,{29:9,211:194}),(7,2,1,{29:9,211:58}),
 (13,2,1,{521:420,859:337,79:30}),
 (29,2,0,{19489:64,947104099:247317283,59:4,349:77}),
 (29,2,1,{19489:3901,947104099:102334596,59:56,349:97})]
for q,tbase,phase,res in examples:
 assert set(res)==set(factor(luc(q))+factor(luc(q)**2+3))-{2}
 U=[[0,0] for _ in range(q)]
 for p,r in res.items():
  assert 0<=r<p
  T=table(q,tbase,p)
  for j,(a,b) in enumerate(T[r]):U[j][0]|=a;U[j][1]|=b
 counts=[tuple(a.bit_count() for a in x) for x in U]
 assert all(x[phase] or x[1-phase]>=2 for x in counts)
 assert min(map(sum,counts))==1
 print('exact obstruction',q,tbase,phase,sorted(res.items()),counts)
print('PASS: six universal phase constraints and twelve actual singleton obstructions')
