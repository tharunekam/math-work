from math import isqrt

def valuation(m,p):
    e=0
    while m%p==0:
        m//=p;e+=1
    return e

def primes(y):
    return [p for p in range(2,y+1) if all(p%d for d in range(2,isqrt(p)+1))]

# Local prime-power inequalities and exceptional-depth substitution.
a=0
for p in primes(101):
    if p==2: continue
    for e in range(101):
        assert (e+1)**2 <= (2 if p==3 else 1)*p**e
        a+=1
# Check exact valuation transfer with small toy congruences (not large-family witnesses).
b=0
for p in primes(19):
    for depth in range(1,5):
        q=p**depth
        for t in range(1,5):
            n=q*t+(q-8 if p==2 else 0)
            if n<=0: continue
            for j in range(1,min(n,101)):
                base=j+8 if p==2 else j
                if base%q:
                    assert valuation(n-j,p)==valuation(base,p)
                    b+=1
# Abstract large-shift bound, using maximum possible integer odd divisor count.
c=0
for L in range(1,501):
    E=L+1
    for j in [8*E*E,8*E*E+1,16*E*E,64*E*E]:
        O=isqrt(2*j)
        assert 2*E*O<=j
        c+=1
print(f'prime_power_checks={a}; valuation_transfer_checks={b}; large_shift_checks={c}; PASS')
