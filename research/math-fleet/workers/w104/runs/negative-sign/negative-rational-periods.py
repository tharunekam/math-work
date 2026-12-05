"""Exact geometric sign and endpoint period of fixed negative odd rational powers."""
import importlib.util
import json
import math
import sys
from pathlib import Path

here=Path(__file__).resolve().parent

def module(name,filename):
    spec=importlib.util.spec_from_file_location(name,here/filename)
    out=importlib.util.module_from_spec(spec);spec.loader.exec_module(out)
    return out
sign=module("sign_data","signed-discriminant.py")
end=module("end_data","endpoints.py")
sp=sign.sp
V,Y=sign.V,sign.Y

def mul(x,y):
    out=0
    while y:
        if y&1:out^=x
        y>>=1;x<<=1
    return out

def power(x,n):
    r=1
    while n:
        if n&1:r=mul(r,x)
        n//=2
        if n:x=end.square(x)
    return r

def dickson(n):
    prev,cur=0,2
    for _ in range(1,n):prev,cur=cur,(cur<<1)^prev
    return cur

def sqrt_bits(x):
    assert not any((x>>i)&1 for i in range(1,x.bit_length(),2))
    return sum(1<<(i//2) for i in range(0,x.bit_length(),2) if x>>i&1)

def parameter(a,b):
    return sqrt_bits(mul(power(dickson(a),b),power(dickson(b),a)))

def half_sum_indicator(a,b):
    D=a*b;h=(a+b)//2
    if h%2==0:return D%8==3
    if D%8!=5:return False
    n=(h-1)//2
    P=sign.folded_bits(h)
    inv=(P^1)>>1
    step=end.rem(power(inv,h),P)
    t=end.rem(2,P)
    for _ in range(n):
        trace=0;v=t
        for k in range(n):
            trace^=(v>>k)&1;v=end.rem(v<<1,P)
        if trace:return False
        t=end.rem(mul(t,step),P)
    return True

def record(a,b):
    D=a*b;F=parameter(a,b);assert F.bit_length()==D+1 and F&3==0
    powers=[i for i in range(D+1) if F>>i&1]
    even=Y+sum(V**(i//2) for i in powers if i%2==0)
    odd=sum(V**(i//2) for i in powers if i%2)
    root=sp.Poly(sp.resultant(even,odd,V),Y,domain=sp.ZZ)
    other=sp.Poly(sp.discriminant(Y+sum(V**i for i in powers),V),Y,domain=sp.ZZ)
    diff=root*root-other
    assert all(z%4==0 for z in diff.all_coeffs())
    num=sum(1<<i for (i,),z in diff.terms() if (int(z)//4)%2)
    c=sign.as_constant(num,sign.packed_mod2(root))
    assert c is None or c==int(D%8 in (3,5))
    assert half_sum_indicator(a,b)==(c==1)
    ep=mul(power(1^(1<<b),a),power(1^(1<<a),b))^(1<<D)
    der=sum(1<<(i-1) for i in range(1,2*D,2) if ep>>i&1)
    if end.gcd(ep,der)!=1:period=None
    else:
        x=2;k=1;period=1;rem=ep
        while rem!=1 and 2*k<=rem.bit_length()-1:
            x=end.rem(end.square(x),rem);g=end.gcd(rem,x^2)
            if g!=1:
                period=math.lcm(period,k);rem=end.divexact(rem,g)
                if rem!=1:x=end.rem(x,rem)
            k+=1
        if rem!=1:period=math.lcm(period,rem.bit_length()-1)
    return dict(a=a,b=b,folded_degree=D,folded_polynomial_bits=hex(F),constant_sign_character=c,
                odd_generic=2*D-(4 if c==1 else 0),even_generic=2*D,endpoint_splitting_period=period)

if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 65
    print(json.dumps([record(a,b) for b in range(3,limit//3+1,2) for a in range(3,b,2)
                      if a*b<=limit and math.gcd(a,b)==1],indent=2))
