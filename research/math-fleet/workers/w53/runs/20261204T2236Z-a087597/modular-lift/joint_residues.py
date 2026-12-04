from itertools import combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path
from hashlib import sha256
import json, sys
sys.set_int_max_str_digits(0)

def coefficients(q, index, output):
    if q == 1:
        return [2]
    s = index * pow(4, -1, q) % q
    b = (78*s*s + 32*s - 20 - 10*output) * pow(20, -1, q) % q
    a = (s - 2*b) % q
    return [4]*a + [8]*b + [2]*q

def prime_above(t):
    for p in range(max(3,t+1),2*(t+1)+1):
        if all(p%d for d in range(2,isqrt(p)+1)):
            return p
    raise AssertionError('Bertrand bound')

def positions(t):
    p = prime_above(t)
    return [2*p*i+(i*i)%p for i in range(t+1)]

def digit_difference(x):
    digits = list(map(int,str(x)))
    return int('0'+''.join(str(abs(a-b)) for a,b in zip(digits,digits[1:])))

def decimal_case(q,r,y):
    cs = coefficients(q,r,y)
    order = 1
    while pow(10,order,q) != 1%q:
        order += 1
    width = ((4+order-1)//order)*order
    locations = positions(len(cs))[1:]
    n = sum(c*10**(width*j) for c,j in zip(cs,locations))
    m = n*(n+1)//2
    d = digit_difference(m)
    assert n%q == r and d%q == y
    assert str(d)[0]=='2' and len(str(d))+1==len(str(m))
    return len(str(m))

largest = 0
cases = 0
for q in (1,3,7):
    pairs = [(r,y) for r in range(q) for y in range(q)] if q<7 else [(0,0),(1,3),(2,5),(6,6)]
    for r,y in pairs:
        largest=max(largest,decimal_case(q,r,y));cases+=1

count = 0
for q in range(1,101):
    if gcd(q,10)!=1: continue
    for r in range(q):
        for y in range(q):
            cs=coefficients(q,r,y);a,b=cs.count(4),cs.count(8)
            # Separate unreduced pair counts, including the coefficient-two blocks.
            paired = (110*a+356*b+33*q + 78*a*(a-1)+312*b*(b-1)+22*q*(q-1)
                      +312*a*b+88*a*q+156*b*q-20)
            assert sum(cs)%q==r and (paired-10*y)%q==0
            count+=1
for t in range(1,110):
    b=positions(t);pairs=[i+j for i,j in combinations_with_replacement(b,2)]
    assert len(pairs)==len(set(pairs))
print(json.dumps(dict(exact_decimal_cases=cases,largest_decimal_input_length=largest,
    full_residue_pairs_checked=count,sidon_sets_checked=109,source_sha256=sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))
