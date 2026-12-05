"""C12 integer arithmetic replay for endpoint mixtures on inherited linear rows."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm
from verify_endpoints import getbase,edges
M=list(combinations_with_replacement(range(13),2));S2=[1 if i==j else 2 for i,j in M]
def mul(a,b):return [a[i]*b[j]+(a[j]*b[i] if i!=j else 0) for i,j in M]
def add(p,q,s):
 for i,v in enumerate(q):p[i]+=s*v
@lru_cache(None)
def margin(D,A):
 r=[D*D*x for x in S2]
 for i,j in edges:
  if any(A[i]) and any(A[j]):add(r,mul(A[i],A[j]),-50)
 return r
@lru_cache(None)
def endpoint_matrix(m,j):
 return tuple(tuple(1-2*(m>>k&1) if i==j else 2*(i==k)*(m>>i&1) for k in range(13)) for i in range(13))
def dual(rows,ts,target):
 qs=[(i,Fraction(q)) for i,q in ts];d=lcm(*(q.denominator for _,q in qs));R=[0]*13
 for i,q in qs:
  assert q>=0 and 0<=i<len(rows);a=int(q*d)
  for j,v in enumerate(rows[i]):R[j]+=a*v
 assert R==[d*z for z in target]
def generators(rows,terms,scale,mode):
 r=[0]*91
 for t in terms:
  if mode=='endpoint':
   w=int(Fraction(t[-1])*scale)
   if t[0]=='square':poly=mul(t[1],t[1])
   elif t[0]=='density':poly=[(50 if (i,j) in edges else 0)-4*s for (i,j),s in zip(M,S2)]
   else:poly=mul(rows[t[0]],rows[t[1]])
  else:
   w=t['numerator']*scale
   if t['kind']=='square':poly=mul(t['linear_coefficients'],t['linear_coefficients'])
   elif t['kind']=='density':poly=[(50 if (i,j) in edges else 0)-4*s for (i,j),s in zip(M,S2)]
   else:
    assert t['kind']=='linear_product';i,j=t['indices'];poly=mul(rows[i],rows[j])
  assert w>=0;add(r,poly,w)
 return r
def endpoint(rows,e):
 ps=e['policies'];z=e['terms'];d=lcm(*(Fraction(t[-1]).denominator for t in z),*(Fraction(t[2]).denominator for t in ps))
 lhs=[0]*91
 assert sum(Fraction(t[2]) for t in ps)==1
 for m,j,q,lo,hi in ps:
  w=Fraction(q);assert w>0 and 0<=m<8192 and 0<=j<13 and not m>>j&1
  dual(rows,lo,[1-2*(m>>k&1) for k in range(13)])
  dual(rows,hi,[2*((m|1<<j)>>k&1)-1 for k in range(13)])
  add(lhs,margin(2,endpoint_matrix(m,j)),int(w*d))
 rhs=generators(rows,z,d,'endpoint');assert lhs==[4*q for q in rhs]
 return len(ps)
