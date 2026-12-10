"""Exact capacity certificate for independent high prime-power periods.

The initial capacity rows are bound to generation 40 cube packet a6a0658.
The strengthened rows and all subsequent rational budgets are checked here.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, prod

CERTS={
    97420733208491869044199:(3,{2:1,3:2,11:2,43:1,307:1,331:1,39161:1,261399601:1}),
    1135879408779734256195614761:(14,{2:3,3:2,5:1,11:2,59:1,3467:1,3617:1,3803:1,9267522907:1}),
    596107814364089:(3,{2:3,13:2,7951:1,55453169:1}),
    671040394220849329:(11,{2:4,3:2,13:2,1031:1,26744889133:1}),
}
# ell, upper bounds at j=1,2,3 (None for uniform ell>=47), denominator,
# certified numerator budgets for successive later levels.
ROWS=[
(5,(2,4,19),1000,[141,110,89,75,65,57,51,46,42,39,36,33,31,29,27,26,25,23,22,21,20,20,19,18]),
(7,(2,4,41),1000,[108,85,70,59,52,46,41,37,34,31,29,27,25,24,22,21,20,19,18,17,17,16,15,15,14,14,13,13,13,12,12,11,11,11,11,10,10,10,10,9,9,9,9,9,8,8,8]),
(11,(2,5,136),2000,[171,135,111,95,82,73,65,59,54,50,46,43,40,38,36,34,32,30,29,28,27]),
(13,(3,16,211),2000,[159,126,104,88,77,68,61,55,50,46,43,40,37,35,33,31,30]),
(17,(3,35,439),1000,[72,57,47,40,35,31,28,25,23,21,20,18,17,16,15,14,14,13,12,12,11,11,11,10]),
(19,(4,42,592),1000,[69,55,45,38,33,30,27,24,22,20,19,18,17,16,15,14,13,13,12,12,11,11,10,10]),
(23,(5,58,992),1000,[65,51,42,36,31,28,25,23,21,19,18,17,15,15,14,13,12,12,11,11,10,10,10,9,9,9,8,8,8]),
(29,(6,87,1863),1000,[60,47,39,33,29,26,23,21,19,18,16,15,14,14,13,12,12,11,11,10,10,9,9,9,8,8,8,8,7,7,7,7,7,6,6,6,6]),
(31,(5,97,2234),1000,[59,46,38,33,28,25,23,21,19,17,16,15,14,13,13,12,11,11,10,10,10,9,9,8,8,8,8,7,7,7,7,7,6,6,6,6,6,6,6,5,5,5,5,5,5,5,5]),
(37,(7,133,3622),1000,[56,44,36,31,27,24,22,20,18,17,15,14,13,13,12,11,11,10,10,9,9,9,8,8,8,8,7,7,7,7,7,6,6,6,6,6,6,5,5,5,5,5,5,5,5,5,5]),
(41,(7,160,4798),1000,[54,43,35,30,26,23,21,19,17,16,15,14,13,12,12,11,11,10,10,9,9,8,8,8,8,7,7,7,7,7,6,6,6,6,6,6,5,5,5,5,5,5,5,5,5,5,4]),
(43,(8,173,5468),1000,[53,42,35,30,26,23,21,19,17,16,15,14,13,12,12,11,10,10,9,9,9,8,8,8,8,7,7,7,7,6,6,6,6,6,6,6,5,5,5,5,5,5,5,5,5,4,4]),
(47,None,1000,[235,108,70,52,41,34,29,25,22,20,18,17,16,14,13,13,12,11,11,10,10,9,9,9,8,8,8,7,7,7,7,6,6,6,6,6,6,6,5,5,5,5,5,5,5,5,5,4,4,4]),
]


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def fib(n):
    if n==0:return 0,1
    a,b=fib(n//2);c,d=a*(2*b-a),a*a+b*b
    return (d,c+d) if n%2 else (c,d)


def L(n):
    a,b=fib(n);return 2*b-a


def quotient(ell,j):
    q=ell**j; n,r=divmod(L(3*q),L(3*q//ell));assert r==0
    return n


def split(ell,j):
    q=ell**j;x,y=L(q),L(q//ell)
    a,r=divmod(x,y);b,s=divmod(x*x+3,y*y+3)
    assert r==s==0 and a*b==quotient(ell,j)
    return a,b


def cap(n,q,step,trial):
    pprod=1;h=0;k=0
    while True:
        k+=1;p=step*q*k+1
        if p%5 not in (1,4) or (trial and not prime(p)):continue
        pprod*=p
        if pprod>n:return h
        h+=1


for p,(w,fs) in CERTS.items():
    assert prod(q**e for q,e in fs.items())==p-1 and all(prime(q) for q in fs)
    assert pow(w,p-1,p)==1 and all(gcd(pow(w,(p-1)//q,p)-1,p)==1 for q in fs)
for ell,ps in [(5,[101,151,12301,18451]),(7,[65269,620929,8844991,599786069]),(11,[97420733208491869044199,9439,2435731,363397849,1135879408779734256195614761])]:
    assert all(p in CERTS or prime(p) for p in ps) and prod(ps)==quotient(ell,2)
a,b=split(13,2)
assert a==596107814364089*671040394220849329
assert cap(b,169,6,True)==14
c,d=split(13,3)
assert cap(c,2197,2,False)==76 and cap(d,2197,6,False)==135
print('four Lucas certificates and strengthened capacity rows passed')
assert 1619**2-1619*1000-1000**2>0
assert [row[0] for row in ROWS]==[p for p in range(5,48) if prime(p)]
checks=0
for ell,hs,den,nums in ROWS:
    s=Q(0) if hs is None else sum(Q(h,ell**j-ell**(j-1)) for j,h in enumerate(hs,1))
    start=1 if hs is None else 4
    for j,num in enumerate(nums,start):
        q=ell**j;v=q-q//ell
        a,b=Q(num,den).as_integer_ratio()
        c,d=(2,1) if ell==5 else (4,2)
        B=c*q*(a*v//(3*b))
        assert B>1 and pow(B,a)*pow(1000,3*b)*pow(v,d*b)>pow(1619,3*b)*pow(v+1,d*b)
        s+=Q(a,b);checks+=1
    assert s<(2 if ell in (5,7) else 1)
    assert start+len(nums)-1>=20
    print(ell,start+len(nums)-1,s)
print('PASS',checks,'exact rational budgets')
