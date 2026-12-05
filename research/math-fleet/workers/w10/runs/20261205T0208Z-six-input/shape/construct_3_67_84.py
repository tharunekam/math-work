"""Generate and verify the three-square family on signed labels 3,67,84."""
import json
from math import gcd,isqrt,prod
from pathlib import Path

K=(3,67,84)
n=25157963478248595011086808548846517496272091066378572808046755247656332723474422014660
d=16990932+31674384*n
abc=sorted((d-k)//(k*k) for k in K)
assert all((d-k)%(k*k)==0 for k in K)
assert gcd(*abc)==1
xs=[70,87,4*d]
ys=[isqrt(prod(1+a*x for a in abc)) for x in xs]
assert all(y*y==prod(1+a*x for a in abc) for x,y in zip(xs,ys))
omitted=prod(1+151*a for a in abc)
assert isqrt(omitted)**2!=omitted
D=6090
u,v=7308,67
A,B=314230,168561
u0=u*isqrt(A*n+B);v0=v*isqrt(613872*n+329296)
assert u0*u0-D*v0*v0==17061744
modulus=2296392840
assert modulus%(A*u)==modulus%v==0
e,f=2029,26
assert e*e-D*f*f==1
def unit_mod(k):
    p,q=e,f
    a,b=1,0
    while k:
        if k%2:a,b=(a*p+D*b*q)%modulus,(a*q+b*p)%modulus
        p,q=(p*p+D*q*q)%modulus,2*p*q%modulus
        k//=2
    return a,b
period=62836620
assert unit_mod(period)==(1,0)
print(json.dumps(dict(K=K,M=1,base_n=n,anchor_parameter=d,abc=abc,
  x=xs,y=ys,unmarked_pair_sum=151,norm_seed=[u0,v0],unit=[e,f],
  discriminant=D,norm=17061744,congruence_modulus=modulus,unit_power=period),indent=2))
