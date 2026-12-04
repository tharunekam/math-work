"""Independently count the genus-two curve in F23,F23^2 and check the trace divisor identity."""
from pathlib import Path
import itertools,json
from sympy import symbols,expand
x=symbols('x');D=9*x**6+32*x**5-100*x**3+32*x+36;h=9*x**3+16*x**2-22*x-2
assert expand(9*D-h**2-20*(x-2)*(x+1)**2*(7*x-8))==0
assert expand(D-25*(x**3-2)**2+16*(x**5-2)*(x-2))==0
p=23
def add(a,b):return ((a[0]+b[0])%p,(a[1]+b[1])%p)
def mul(a,b):return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
nums=[]
for deg in [1,2]:
 F=[(i,j)for i in range(p)for j in range(p if deg==2 else 1)];s={mul(i,i)for i in F};n=2
 for t in F:
  v=(0,0)
  for c in [9,32,0,-100,0,32,36]:v=add(mul(v,t),(c,0))
  n+=1 if v==(0,0)else 2 if v in s else 0
 nums.append(n)
a=p+1-nums[0];b=(nums[1]-1-p*p+a*a)//2;poly=(p*p,-p*a,b,-a,1);assert poly==(529,253,69,11,1)
def times(u,v):
 c=[0]*7
 for i in range(4):
  for j in range(4):c[i+j]+=u[i]*v[j]
 for i in range(6,3,-1):
  for j in range(4):c[i-4+j]-=c[i]*poly[j]
 return tuple(k%3 for k in c[:4])
one=(1,0,0,0);t=(0,1,0,0);powers=[one]
for i in range(20):powers.append(times(powers[-1],t))
assert powers[20]==one and powers[10]==(2,0,0,0) and len(set(powers[:20]))==20
# An element of order 20 cannot belong to F3, F9, or F27; certify irreducibility as well.
from sympy import Poly
assert Poly(sum(c*x**i for i,c in enumerate(poly)),x,modulus=3).is_irreducible and pow(6,5,23)==2
print(json.dumps(dict(p=23,degree_one_residue=6,counts=nums,frobenius=list(poly),mod3_irreducible=True,order=20,tenth_power_minus_identity=True,trace_generator_coefficients=[-10,0,-6,13],norm_divisor_identity=True,overlap_divisor_identity=True,original_solved=False),indent=2))
