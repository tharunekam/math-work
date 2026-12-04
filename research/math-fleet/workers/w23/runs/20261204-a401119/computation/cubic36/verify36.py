"""Independent replay. Ordinary computation, not a Lean checker receipt."""
from itertools import combinations
from math import gcd, prod
from pathlib import Path

M=(1<<36)-1
P=(1<<36)|119
def reduce_poly(v):
    while v.bit_length()>36:
        v^=P<<(v.bit_length()-37)
    return v
def multiply(a,b):
    return reduce_poly(sumless(a<<j for j in range(b.bit_length()) if b>>j&1))
def sumless(xs):
    z=0
    for x in xs:z^=x
    return z
def power(a,e):
    if e==0:return 1
    y=power(a,e//2)
    return multiply(multiply(y,y),a) if e%2 else multiply(y,y)
def rot(s):
    return min(tuple(sorted((x+j)%36 for x in s)) for j in range(36))
def isprime(p):
    return p>1 and all(p%d for d in range(2,int(p**.5)+1))
fs=[3,3,3,5,7,13,19,37,73,109]
assert prod(fs)==M and all(map(isprime,fs))
assert power(2,M)==1 and all(power(2,M//p)!=1 for p in set(fs))
# A degree-36 binary quotient has 2^36 elements. An element of order
# 2^36-1 exhausts its nonzero elements and proves it is a field.
R={(u<<j)%4095 for u in (73,731,2047) for j in range(12)}
all_supports=list(combinations(range(36),3))
perms=[s for s in all_supports if gcd(sum(1<<i for i in s),M)==1]
keep=[s for s in perms if sum(1<<i for i in s)%4095 in R]
seeds={rot(s) for s in keep}
assert len(keep)==36*7
rows=Path(__file__).with_name('degree36.out').read_text().splitlines()
excluded=set()
for r in rows:
    i,j,d,typ,steps,b,*values=r.split()
    i,j,d,b=map(int,(i,j,d,b)); values=list(map(int,values))
    assert d==1+(1<<i)+(1<<j)
    if typ=='none':
        assert (i,j)==(9,18) and not values
        continue
    assert (0,i,j) in seeds and len(set(values))==6
    assert all(0<=v<=M and (power(v^1,d)^power(v,d))==b for v in values)
    excluded.add((0,i,j))
assert seeds-excluded=={(0,9,18)} and len(excluded)==6
print('modulus',P,'full multiplicative order',M)
print('binary cubic supports',len(all_supports),'unit supports',len(perms),'through degree-12 sieve',len(keep))
print('excluded orbits',sorted(excluded),'all 36 individual derivatives replayed')
print('remaining cubic orbit',(0,9,18),'exponent',1+(1<<9)+(1<<18),'rotations',36)
