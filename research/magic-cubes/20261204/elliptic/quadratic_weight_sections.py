"""Exact elementary section tests on one rational quadratic weight."""
from itertools import combinations
from sympy.polys import ring
from sympy.polys.fields import field
from sympy.polys.domains import QQ
import sympy as S
K,s=field('s',QQ)
v=(1-s**2)/(s**2+K(1)/2)
w=(s-1)*(s-K(1)/2)/(2*s**2+1)
D=v*(1-v)
P=(-4*D,4*D*(2*v-1))
Q=(2*D,4*D*(2*w-1))
T=(0*s,4*D)
assert w*(1-w)*(-8)==D
def add(A,B):
 if A is None:return B
 if B is None:return A
 x,y=A;z,t=B
 if x==z and y==-t:return None
 m=(t-y)/(z-x) if x!=z else 3*x*x/(2*y)
 a=m*m-x-z
 return a,m*(x-a)-y
def neg(A):return None if A is None else (A[0],-A[1])
def mul(A,n):
 if n<0:return mul(neg(A),-n)
 if n==0:return None
 B=mul(A,n//2);B=add(B,B)
 return add(A,B) if n%2 else B
def cubediv(f):
 # Signed valuations of all finite irreducible divisors, modulo 3.
 ans={}
 for pol,k in [(f.numer,1),(f.denom,-1)]:
  for h,j in pol.factor_list()[1]:
   e=(k*j)%3
   if e:ans[h.monic()]=e
 return ans
def support_degree(a,b):
 return sum(h.degree() for h in a.keys()|b.keys() if a.get(h,0)!=b.get(h,0))
if __name__=='__main__':
 data={}
 for n,a in [(1,-3),(1,3),(-2,0),(4,0),(-2,3),(-2,-3),(4,3),(4,-3)]:
  Z=add(mul(P,n),mul(Q,a))
  h=(Z[1]+4*D)/(8*D)
  assert not cubediv(h/v) and not cubediv((1-h)/(1-v))
  data[n,a]=cubediv(h-v)
 for (a,f),(b,g) in combinations(data.items(),2):
  n=support_degree(f,g)
  print(a,b,'finite branch points',n,'ratio-cover genus at least',n-2)
