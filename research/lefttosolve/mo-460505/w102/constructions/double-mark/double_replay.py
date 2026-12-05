"""Independent exact double-mark necessary condition replay; no external packages."""
from collections import Counter,defaultdict
from itertools import product,combinations
from functools import lru_cache
V=list(product(range(3),repeat=6))
# use little-endian coordinate encoding for normal-form labels only
V=[tuple((i//3**j)%3 for j in range(6)) for i in range(729)]
zero=V[0]
@lru_cache(None)
def plus(x,y):return tuple((a+b)%3 for a,b in zip(x,y))
@lru_cache(None)
def minus(x):return tuple((-a)%3 for a in x)
def diff(x,y):return plus(x,minus(y))
def canon(x):return min(x,minus(x))
def label(x):return sum(a*3**i for i,a in enumerate(x))
def total(L):
 s=zero
 for x in L:s=plus(s,x)
 return s
def support(L):
 a,b,c=L;d=diff(b,a);e=diff(c,a)
 return {canon(d),canon(e),canon(diff(d,e)),canon(plus(d,e))}
class Fail(Exception):pass
class Model:
 def __init__(self):self.J={};self.native=set();self.nonshort=set()
 def copy(self):
  m=Model();m.J=self.J.copy();m.native=self.native.copy();m.nonshort=self.nonshort.copy();return m
 def insert(self,L):
  x,y,z=L
  if len(set(L))!=3:raise Fail('invalid triple')
  D={canon(diff(a,b)) for a,b in combinations(L,2)};t=total(L)
  if t==zero:
   assert len(D)==1;d=next(iter(D))
   if d in self.nonshort:raise Fail('line conflict')
   if any(canon(plus(d,s)) in self.native or canon(diff(d,s)) in self.native for s in self.native if s!=d):raise Fail('line conflict')
   self.native.add(d)
  else:
   assert len(D)==3
   if (D|{canon(t)})&self.native:raise Fail('line conflict')
   self.nonshort.update(D|{canon(t)})
  if any(d in self.J and self.J[d]!=t for d in D):raise Fail('line conflict')
  self.J.update({d:t for d in D})
 def join(self,x,y):
  t=self.J.get(canon(diff(x,y)))
  return None if t is None else diff(t,plus(x,y))
 def close(self,P):
  P=set(P)
  while True:
   prev=(len(P),len(self.J))
   # synchronous joins; do not trust the C++ queue algorithm
   P|={z for x,y in combinations(P,2) if (z:=self.join(x,y)) is not None}
   if len(P)>27:raise Fail('oversized or overlap')
   by=defaultdict(set)
   for x,y in product(P,repeat=2):
    if x!=y:by[diff(y,x)].add(x)
   if any(len(xs)>3 for xs in by.values()):raise Fail('oversized or overlap')
   ext=set()
   for d,xs in by.items():
    if len(xs)==3:self.insert(tuple(xs))
    elif len(xs)==2:
     x,y=xs;z=self.join(x,y)
     if z is not None:ext.update([z,plus(z,d)])
   P|=ext
   if len(P)>27:raise Fail('oversized or overlap')
   if (len(P),len(self.J))==prev:return P
A=[zero,V[1],V[3]];B=[zero,V[9],V[27]];a,b=A[1:];c,d=B[1:];g=plus(a,c);h=plus(b,d);delta=plus(g,h)
P={plus(x,y) for x,y in product(A,B)}|{minus(delta),minus(h)}
base=Model();base.insert(A);base.insert(B)
for u in (plus(diff(a,b),diff(c,d)),diff(diff(a,b),diff(c,d)),plus(b,d),diff(b,d)):base.insert([zero,u,minus(u)])
known=support(A)|support(B)
survivors=[];ph=Counter();qh=Counter();sizes=Counter()
for p in V[:82]:
 m=base.copy();C=[zero,g,p]
 if len(set(C))!=3 or total(C)==zero:ph['collinear']+=1;continue
 if support(C)&known or support(C)&m.native:ph['support']+=1;continue
 try:m.insert(C);Q=m.close(P)
 except Fail as e:ph[str(e)]+=1;continue
 for q in V[:(82 if label(p)<81 else 244)]:
  D=[zero,minus(delta),q]
  if len(set(D))!=3 or total(D)==zero:qh['collinear']+=1;continue
  if support(D)&(known|support(C)):qh['support']+=1;continue
  n=m.copy()
  try:n.insert(D);R=n.close(Q)
  except Fail as e:qh[str(e)]+=1;continue
  survivors.append((label(p),label(q),len(R)));sizes[len(R)]+=1
print('p',dict(ph),'q',dict(qh),'survivors',len(survivors),'sizes',dict(sizes))
for row in sorted(survivors):print(*row)
