from math import gcd
from pathlib import Path

def rem(a,b):
    while a.bit_length()>=b.bit_length(): a ^= b << (a.bit_length()-b.bit_length())
    return a
def mul(a,b,p):
    z=0
    while b:
        if b&1: z ^= a
        b >>= 1; a <<= 1
        if a.bit_length()>=p.bit_length(): a ^= p
    return z
def pgcd(a,b):
    while b: a,b=b,rem(a,b)
    return a
for k in range(1,7):
    q=1<<k; V=q*q+q+1; P=(1<<(q+1))|3
    x=1; allowed=[]; hist={}
    for d in range(1,V):
        x=mul(x,2,P)
        if gcd(d,V)!=1: continue
        y=x
        for _ in range(k): y=mul(y,y,P)
        g=pgcd(P,mul(x,y,P)^x^1)
        if k%2==0: assert rem(g,7)==0
        hist[g.bit_length()-1]=hist.get(g.bit_length()-1,0)+1
        if g==(7 if k%2==0 else 1): allowed.append(d)
    assert allowed==list(map(int,Path(f'sieve-{k}.txt').read_text().split()))
    print(k,len(allowed),hist)
