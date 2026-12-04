from math import prod
from sympy import factorint, integer_nthroot

# All logarithmic comparisons are exponentiated to exact positive integers.
def numerator_14(m):
    return (m**8)*(2**21)*(3**26)*(7**3)

def height_dominates(m, exceptional):
    return (m**4)**858 > (16*3**(9 if exceptional else 3))**858 * numerator_14(m)**108

for n in range(13,64):
    primes=list(factorint(n))
    w=len(primes)
    k=2*(n*n-sum((n//p)**2 for p in primes))
    v=prod(p for p in primes if p>3)**3*2**(6*w+9)*3**(9*w+8)
    assert 4*w*286 <= 8*k and v**286 <= numerator_14(1)**k
# The lower bound has slope 1/27 > 8/858 in log(m).
assert height_dominates(1024,True)

for m in range(2,1024):
    pf=factorint(m)
    if max(pf.values())>=3: continue
    exceptional=m%9 in {2,7} and any(p%6==1 for p in pf)
    if height_dominates(m,exceptional): continue
    M=m//9 if m%9==0 else m
    u=6 if m%9==0 else 2
    max_a=int(integer_nthroot(numerator_14(m)*M**572*3**1287,429)[0])
    print(m,M,u,max_a)
