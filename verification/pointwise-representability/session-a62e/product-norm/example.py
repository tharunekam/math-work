"""Concrete audit of the product criterion. Python 3, standard library."""
from math import isqrt, prod, gcd
import json

P = [p for p in range(7, 9240, 4) if all(p%d for d in range(2,isqrt(p)+1))]
B = 9283*9311
assert len(P)==575 and B==86434013
assert all(p%4==3 and all(p%d for d in range(2,isqrt(p)+1)) for p in [9283,9311])

def screened(r):
    return (r>0 and r%4==1 and (r%3!=0 or (r%9==0 and r%27!=0)) and
            all(r%p!=0 for p in P))

n = 2160851055
offsets = [9**3+1,9**2+1]
r,s = [n-x for x in offsets]
assert all(screened(v) and v>B for v in (r,s)) and r==25*B
assert all(r%p==0 and r%(p*p)!=0 for p in [9283,9311])
assert s==21253**2+41342**2
h = B
assert h*r*s == 8782473626917**2 + 18067993209494**2
assert gcd(r,s)==1 and h*gcd(r,s)**2 < B**2
assert n == 3**4+1+21253**2+41342**2

# Verify the modular parts of the symbolic equality example without building 9^L.
# D = 81(9^L-1)/(4B) is even, divisible by 3 and by each prime of P.
L=prod(p-1 for p in P+[9283,9311])
mod=4*B*6*prod(P)
assert 81*(pow(9,L,mod)-1)%mod==0
assert L>0 and 81*(9**10-1)>4*B and L>10
assert screened(B)
print(json.dumps(dict(prime_count=len(P),threshold=B,input=n,offsets=offsets,
    residuals=[r,s],gcd=gcd(r,s),correction=h,product_norm_roots=[8782473626917,18067993209494],
    lhs=h*gcd(r,s)**2,rhs=B**2,winning_free_roots=[21253,41342],
    symbolic_example=dict(L_decimal_digits=len(str(L)),divisibility_verified=True)),indent=2))
