"""Parity refinement of subgroup agreement, using cyclic binary polynomials mod 4."""
from functools import cache
from math import gcd,isqrt

def rem(a,b):
    while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

def binomial_sum_mod4(h,e):
    mask=(1<<h)-1
    def rot(x,s):
        s%=h; return ((x<<s)&mask)|(x>>(h-s))
    lo,hi=1,0
    for j in range(e.bit_length()):
        if (e>>j)&1:
            shifted=rot(lo,1<<j)
            hi^=rot(hi,1<<j)^(lo&shifted)^(rot(lo,1<<(j-1)) if j else 0)
            lo^=shifted
    return (lo&1)+2*(hi&1)

def coefficients(h,r):
    P=0;seen=set()
    for k in range(r):
        if k in seen:continue
        twice=(h*binomial_sum_mod4(h,h*k)-pow(2,h*k,4))%4
        assert twice%2==0
        odd=1^(twice//2);j=k
        while j not in seen:
            seen.add(j);P|=odd<<j;j=2*j%r
    return P

def parity_weight(h,r):
    P=coefficients(h,r)
    return r-(pgcd((1<<r)|1,P).bit_length()-1)

def divisors(n):return sorted({v for j in range(1,isqrt(n)+1) if n%j==0 for v in (j,n//j)})

def forced_by_average(h,m):
    return any((g:=gcd(h,(1<<k)-1))*(g+1)>4*((1<<k)-1) for k in divisors(m))

if __name__=='__main__':
    from math import comb
    for h in range(3,36,2):
        for e in range(75):assert binomial_sum_mod4(h,e)==sum(comb(e,j) for j in range(0,e+1,h))%4
    print('independent direct binomial tests',17*75)
    for m in range(2,33):
        N=(1<<m)-1
        for h in divisors(N):
            r=N//h
            if not 2*r<h+1<=4*r or forced_by_average(h,m):continue
            w=parity_weight(h,r)
            if h+1+2*w>4*r:
                print(m,h,r,w,h+1+2*w,4*r,flush=True)
