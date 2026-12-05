"""Recheck the four subgroup obstructions only with integer binary polynomial division."""
import json
from pathlib import Path

def rem(x,f):
    while x.bit_length()>=f.bit_length():x^=f<<(x.bit_length()-f.bit_length())
    return x

def gcd(x,y):
    while y:x,y=y,rem(x,y)
    return x

def square(x):
    y=0
    for i in range(x.bit_length()):
        if x>>i&1:y|=1<<(2*i)
    return y

def primes(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%k for k in range(2,int(p**.5)+1))]

for cert in json.loads(Path(__file__).with_name('subgroup-certificates.json').read_text()):
    f=int(cert['minpoly'],16);h=cert['h'];m=cert['order_of_two'];pairs=cert['pairs']
    # Irreducibility by Frobenius, and exact multiplicative order of X mod f.
    assert f.bit_length()-1==m
    x=2
    for j in range(1,m+1):
        x=rem(square(x),f)
        if j<=m//2: assert gcd(x^2,f)==1
    assert x==2 and rem((1<<h)^1,f)==0
    assert all(rem((1<<(h//p))^1,f)!=0 for p in primes(h))
    roots=[t for pair in pairs for t in pair]
    assert len(set(roots))==len(roots)==cert['subgroup_input_count'] and min(roots)>=0 and max(roots)<h
    common=rem((1<<pairs[0][0])^(1<<pairs[0][1]),f)
    assert common and all(rem((1<<i)^(1<<j),f)==common for i,j in pairs)
    members={rem(1<<i,f) for i in range(h)}|{0}
    assert sum((x^1) in members for x in members)==cert['direction_one_count']
    assert sum((x^common) in members for x in members)==len(roots)
    print(h,m,hex(f),hex(common),len(roots),flush=True)

from fractions import Fraction
from math import gcd as integer_gcd, lcm

def divisors(n):return [d for d in range(1,n+1) if n%d==0]
def totient(n):
    value=n
    for p in primes(n):value-=value//p
    return value

def derivative(d):
    p=1
    for i in range(d.bit_length()):
        if d>>i&1:p^=p<<(1<<i)
    return p^(1<<d)

for d in [91,217]:
    n=22;N=(1<<n)-1
    assert integer_gcd(d,N)==1
    for m in divisors(n):
        for j in range(m):
            h=integer_gcd(d-(1<<j),(1<<m)-1)
            assert h*(h+1)<=4*((1<<m)-1)
    f=derivative(d)^1;xx=2
    for _ in range(n):xx=rem(square(xx),f)
    assert gcd(f,xx^2).bit_length()-1==4
    print('all subfield averages pass; output-one fibre size four',n,d)
assert 217%89==128%89 and (217+128)%23==0 and 89+23>4*23
hs=[89,117,451,2169];o=[11,12,20,24]
for h,k in zip(hs,o):assert len({pow(2,i,h) for i in range(k)})==k and pow(2,k,h)==1
prod=Fraction(1)
for h,k in zip(hs,o):prod*=1-Fraction(k,totient(h))
for h,k in [(117,12),(2169,24)]:
    for a in (1,2,4,5,7,8):
        favorable=sum(pow(2,j,h)%9==a for j in range(k))
        total=sum(i%9==a and integer_gcd(i,h)==1 for i in range(h))
        assert Fraction(favorable,total)==Fraction(k,totient(h))
assert 1-prod==Fraction(3673,11520) and lcm(*o)==1320
print('union fraction for 1320 | n',1-prod)
