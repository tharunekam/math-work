"""Check the explicit norm-one recurrence, integer reconstruction and the two forced marks."""
from math import isqrt,prod
p,s,A,B,D=9,26,49200,-5178,5116800
u,v=65599,29
h,j=u*u+D*v*v,2*u*v
assert u*u-D*v*v==1 and h*h-D*j*j==1
U,V=339671622,150162
for n in range(32):
    assert U*U-D*V*V==B*B
    r,rem=divmod(U-B,2*A)
    assert rem==0 and r*(A*r+B)==26*V*V
    abc=s*p-1,r*p-1,A*r+B-1
    for x in (1,2*p+1):
        val=prod(1+a*x for a in abc);assert isqrt(val)**2==val
    W,Z=h*U+D*j*V,j*U+h*V
    assert W>U and Z>V;U,V=W,Z
print('Confirmed 32 increasing integral models, both prescribed input values and the unit identity.')
