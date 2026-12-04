from math import gcd, isqrt
from itertools import combinations

def fac(n):
    out={}; d=2
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1; n//=d
        d=3 if d==2 else d+2
    if n>1: out[n]=out.get(n,0)+1
    return out

def tau(n):
    z=1
    for v in fac(n).values():z*=v+1
    return z

def oddpart(n):
    while n%2==0:n//=2
    return n

# Independent exhaustive small arithmetic checks, not proof of universal claims.
count=0; pairs=0
for x in [3,5,7,9,11,13]:
    for h in range(1,4):
        factors=[oddpart(x-1),oddpart(x+1)]+[oddpart(x**(2**i)+1) for i in range(1,h)]
        for a,b in combinations(factors,2):
            assert gcd(a,b)==1; pairs+=1
        assert all(y>1 for y in factors[2:])
        assert x==3 or any(y>1 for y in factors[:2])
        e=2**h
        for a in range(1,9):
            m=2**a*(x**e-1)
            bound=(a+h+3)*2**(h-1+(x>=5))
            assert tau(m)>=bound; count+=1

# Additional even-exponent Zsigmondy numerical margins for small p and e.
count2=0
for p in [3,5,7,11,13]:
    for e in [2,4,6,8,10,12]:
        u=oddpart(e); h=(e//u).bit_length()-1
        for a in [1,2,5]:
            assert tau(2**a*(p**e+1)) >= (a+2)*2**tau(u)
            assert tau(2**a*(p**e-1)) >= (a+h+3)*2**(tau(e)-2)
            count2+=1

W=360360; a=17; h=18; e=2**h; p=196681; T=(a+1)*(e+1)
assert fac(p)=={p:1}
assert (pow(2,a,W)*pow(p,e,W)+T-2)%W==0
assert (a+h+3)*2**h >= T+2**a
for t in range(100):
    hh=h+60*t; ee=2**hh; TT=(a+1)*(ee+1)
    assert (pow(2,a,W)*pow(p,ee,W)+TT-2)%W==0
    assert (a+hh+3)*2**hh >= TT+2**a
print('elementary dyadic checks',count,'coprimality pairs',pairs,'general even exponent checks',count2)
print('dyadic example',a,h,e,p,T,'predecessor lower',(a+h+3)*2**h,'required',T+2**a,'100 progression members passed')
# Explicit two-sided obstruction; exponent not a power of two.
a=5;e=3002994;p=4324321;u=e//2;T=(a+1)*(e+1)
assert fac(p)=={p:1}; assert fac(e)=={2:1,3:5,37:1,167:1}
assert (pow(2,a,W)*pow(p,e,W)+T-2)%W==0
lo=(a+2)*2**tau(u); hi=(a+4)*2**(tau(e)-2)
assert 2**a<T-2 and lo>T-2**a and hi>=T+2**a
print('even example',a,e,p,T,'tau(odd exponent)',tau(u),'successor lower',lo,'predecessor lower',hi)
print('PASS')
