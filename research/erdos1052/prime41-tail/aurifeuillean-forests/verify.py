"""Exact finite arithmetic checks for the Aurifeuillean forest argument."""
from fractions import Fraction as F
from itertools import product

lo, hi = F(63,64), F(325,256)

def possible(mult, v):
    n = mult * 41**v
    # Only shifts with 2^k comparable to n can meet (lo,hi).
    z = n.bit_length()
    return [k for k in range(z-3,z+4) if lo < F(n)/F(2)**k < hi]

for mult, v, expected in [(1,0,[0]),(1,1,[]),(1,2,[]),(5,0,[2]),(5,1,[])]:
    # v=0,mult=1 includes k=0; the checked shift range has no omitted solution.
    n=mult*41**v
    r=possible(mult,v)
    assert r==expected
    assert F(n,2**(n.bit_length()+3))<lo
    assert F(n,2**max(0,n.bit_length()-3))>hi or n==1
    print(f'mult={mult} valuation={v} shifts={r}')

powers=[pow(2,k,11) for k in range(1,11)]
assert sorted(powers)==list(range(1,11))
for t in range(11):
    if t==1: continue
    assert any((1+y*(t-1))%11==0 for y in powers)
print('mod11: all ten t != 1 residues have a forbidden chain vertex')

# Ascending coefficients of (x^2-x+1)*(x^8+x^7-x^5-x^4-x^3+x+1).
a=[1,-1,1]; b=[1,1,0,-1,-1,-1,0,1,1]
c=[0]*(len(a)+len(b)-1)
for i,j in product(range(len(a)),range(len(b))): c[i+j]+=a[i]*b[j]
assert c==[1,0,0,0,0,-1,0,0,0,0,1]
print('Phi6(x) divides Phi6(x^5): exact coefficient identity')

for m in range(10,100):
    t=2**m; d=2*m+1
    fm,fp=2*t*t-2*t+1,2*t*t+2*t+1
    assert fm*fp==4**d+1
    assert (m%4==0 and fm%5!=0 and fp%5==0) or (m%4==1 and fm%5==0 and fp%5!=0) or m%4 in (2,3)
    assert lo < F(fm,2**d) < F(fp,2**d) < F(65,64)
    assert t-1 < F(fm,2*t-1) < t
    assert (2*t+1)**2>fm and 2*(t+1)**2>fm+1
assert 41**142 < 2**761 < 41**143
print('m>=761: 41^V>2^m implies V>=143')
print('finite arithmetic checks passed; general forest argument is in README.md')
