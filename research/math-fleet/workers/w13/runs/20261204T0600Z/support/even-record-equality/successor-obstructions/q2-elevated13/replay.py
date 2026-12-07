from collections import Counter, defaultdict
from math import gcd, lcm
from itertools import product
import json
W=360360
C=5460
M0=lcm(W,16,25)
M=M0*17*19*31
# for t in Z/M0Z, local base wheel conditions are exact; t stands for ell.
def f(t,a,p):
    return (2*pow(C*pow(13,t,p),t-1,p)+2*pow(a,6,p)-2)%p
# exponent reduction is valid as t is a unit modulo M0 and all p-1 divide M0.
def goodwheel(t):
    return gcd(t,M0)==1 and t%10==9 and t%11 in (2,9) and pow(t,6,13)==1
base=Counter((t%16,t%18,t%30,(2*pow(t,6,25)-2)%25) for t in range(1,M0) if goodwheel(t))
weights=Counter(); by19=Counter(); seeds={}
for (e17,e19,e31,b25),cnt in base.items():
    counts=[Counter(f(e,a,p) for a in range(1,p)) for e,p in [(e17,17),(e19,19),(e31,31)]]
    for (x,cx),(y,cy),(z,cz) in product(*(c.items() for c in counts)):
        weights[b25,x,y,z]+=cnt*cx*cy*cz
# CRT for n endpoint cells. n ≡0 mod 2W, n ≡b25 mod25 (consistent mod5).
def crt(a,m,b,p):
    return a+m*((b-a)*pow(m,-1,p)%p)
def endpoint(cell):
    b,x,y,z=cell
    a=(2*W)*((b//5)*pow((2*W)//5,-1,5)%5)
    mod=M0
    for b,p in [(x,17),(y,19),(z,31)]:
        a=crt(a,mod,b,p); mod*=p
    return a
assert M0==2*W*5
# independent divisor-count table by divisors of M (factorization explicit).
primes=[(2,4),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(31,1)]
D={1:1}
for p,e in primes:
    D={d*p**i:c*(i+1) for d,c in D.items() for i in range(e+1)}
assert max(D)==M
bound=2*D[M]-3
# classify first failing shifts; at a residue cell the paired sieve depends only on n mod M.
first=Counter(); surviving={}; rejects_by19=Counter(); by_residue=Counter(); checks=0
for cell,c in sorted(weights.items()):
    a=endpoint(cell)
    assert all(a%p==b for b,p in zip(cell,[25,17,19,31])) and a%(2*W)==0
    for j in range(1,bound+1):
        checks+=1
        if 2*D[gcd(a-j,M)]>j+2:
            first[j]+=c; rejects_by19[cell[2]]+=c; break
    else:
        surviving[cell]=c; by_residue[cell[2]]+=c
# exact survivor values for mod19 before considering all modulus
r19={str(e): sorted({f(e,a,19) for a in range(1,19)}) for e in [1,5,7,11,13,17]}
print(json.dumps(dict(M0=M0,M=M,base_classes=sum(base.values()),groups=len(base),parameter_classes=sum(weights.values()),endpoint_cells=len(weights),bound=bound,checks=checks,surviving_cells=len(surviving),surviving_classes=sum(surviving.values()),first_failures=dict(sorted(first.items())),mod19_images=r19,surviving_mod19_weights=dict(sorted(by_residue.items())),surviving_table=[[list(k),v] for k,v in sorted(surviving.items())]),sort_keys=True,separators=(',',':')))
