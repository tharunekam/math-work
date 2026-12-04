from fractions import Fraction
from math import gcd,prod
from itertools import product
import json

def f(x):return prod(x+i for i in range(-3,4))
def q(u):return u**7-42*u**5-44*u**4+465*u**3+900*u**2
checks=0;gchecks=0
for x in range(4,161):
 u=x*x-4
 assert f(x)**2==q(u)
 for y in range(x+1,2*x):
  v=y*y-4
  g=gcd(u,v)
  pp=prod(gcd(x+i,y+j) for i,j in product((-2,2),repeat=2))
  assert (16*g)%pp==0
  gchecks+=1
  a,b=f(x),f(y)
  if b>=128*a:continue
  r=Fraction(v,u); R=Fraction(b*b,a*a)
  assert r**7<R<(r+Fraction(42,u*u))**7
  assert q(2*v)*q(u)<q(v)*q(2*u)
  checks+=1
pell=[]; k,t=2,1
for _ in range(7):
 assert k*k-3*t*t==1 and 1<=t<=k-1 and (t-k+1)%2==0
 js=range(1-k,k,2)
 assert sum(j*j for j in js)==k*t*t
 X=k+3; U=X*X-t*t
 assert prod(X+j for j in js)**2==prod(U+t*t-j*j for j in js)
 pell.append([k,t]);k,t=2*k+3*t,k+2*t
h=49;s=328
assert Fraction(h,1)+Fraction(9,100*49)<Fraction(3,20)*s
assert 5000**3>307200**2
print(json.dumps({'length7_product_identities':157,'length7_gcd_divisibilities':gchecks,'length7_exact_power_and_monotonicity_tests':checks,'pell_controls':pell,'explicit_exponent':'8/3','gap_exponent':'5/3'},indent=2))
