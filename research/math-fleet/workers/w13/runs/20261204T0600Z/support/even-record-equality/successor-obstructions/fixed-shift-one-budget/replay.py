from math import isqrt, prod
import json
W = 360360
def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))
P = [v+1 for v in range(13,W+1) if W%v==0 and prime(v+1)]
roots = [[p, sum((pow(a,6,p)+5)%p==0 for a in range(1,p))] for p in P]
total = prod(p-1 for p,k in roots)
zero = prod(p-1-k for p,k in roots)
one = sum(k*prod(t-1-h for t,h in roots if t!=p) for p,k in roots)
seed=876395521
assert prime(seed) and seed%W==1 and seed%23==2 and seed%29==6
classes = sorted(a for a in range(1,W*23*29, W) if a%23 in (2,21) and a%29 in (6,23))
assert all((13+2*pow(a,6,p)-2)%p==1 for a in classes for p in (23,29))
assert all((p-1) and W%(p-1)==0 for p in P)
assert len(P)==60 and sum(k>0 for p,k in roots)==15
result={"primes":P,"positive_root_counts":[[p,k] for p,k in roots if k],"total":str(total),"zero":str(zero),"one":str(one),"excluded_all_bases":str(total-zero-one),"excluded_ell_divides_r":str(total-zero),"explicit_classes":classes,"explicit_modulus":W*23*29,"prime_seed":seed,"trial_division_limit":isqrt(seed)}
print(json.dumps(result,separators=(',',':')))
