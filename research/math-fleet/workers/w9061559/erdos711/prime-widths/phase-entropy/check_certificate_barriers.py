import json
from itertools import product
from math import comb, prod

C = dict(families=0, plane_sizes=0, directions=0, progression_sites=0,
         folded_pairs=0, crt_phases=0, window_checks=0, bad_probabilities=0,
         budget_examples=0, failures=0)

def primes(lo, hi):
    return [p for p in range(max(2, lo), hi+1)
            if all(p % d for d in range(2, int(p**0.5)+1))]

for r in range(2, 7):
    for P in (2, 3, 7, 19, 47, 100, 257, 511):
        B = 1
        while B**r <= 2*P:
            B += 1
        w = [B**i for i in range(r)]
        A = set()
        for j in range(r):
            plane = {sum((j-i)*v[i]*w[i] for i in range(r))
                     for v in product(range(B), repeat=r) if v[j] == 0}
            assert len(plane) <= B**(r-1)
            C['plane_sizes'] += 1
            A.update(plane)
        assert len(A) <= r*B**(r-1)
        assert all(abs(x) <= (r-1)*(B**r-1) for x in A)
        starts = {}
        for d in range(P+1, 2*P+1):
            v = [(d//x)%B for x in w]
            assert sum(a*x for a,x in zip(v,w)) == d
            a = -sum(i*v[i]*w[i] for i in range(r))
            starts[d] = a
            k = 4*r+3
            Q = 4*P*(k-1)+1
            sites = [a+j*d for j in range(r)]
            for j,x in enumerate(sites):
                assert x in A and x == sum((j-i)*v[i]*w[i] for i in range(r))
                C['progression_sites'] += 1
            for i in range(r):
                for j in range(i+1,r):
                    z = abs(sites[j]%Q-sites[i]%Q)
                    assert min(z,Q-z) == (j-i)*d
                    C['folded_pairs'] += 1
            assert a-min(A) >= 0 and a-min(A)+(k-1)*d <= max(A)-min(A)+2*P*(k-1)
            C['window_checks'] += 1
            C['directions'] += 1
        M, L = 0, 1
        for p in primes(P+1,2*P):
            M += L*((-starts[p]-M)*pow(L,-1,p)%p)
            L *= p
        for p in primes(P+1,2*P):
            assert all((M+starts[p]+j*p)%p == 0 for j in range(r))
            C['crt_phases'] += 1
        C['families'] += 1

for r in range(2, 13):
    for k in range(4*r, 4*r+61):
        a=4*r
        bad=sum(comb(k,j)*a**j*(k-a)**(k-j) for j in range(r))
        assert 4*bad < k**k
        C['bad_probabilities'] += 1

# Exact asymptotic-budget examples using integer powers and the crude bound
# log P <= bit_length(P); g_lower below is only a numeric test proxy, not a prime count.
# At P=2^(60u), k=P^(1/4), r=2,3 the resulting 1/3-1/12 exponent
# makes the digit support eventually smaller than the proxy g_lower/k.
for u in (2, 3, 4, 5):
    P=2**(60*u)
    k=2**(15*u)
    g_lower=P//P.bit_length()
    for r in (2,3):
        lo,hi=1,2**(60*u//r+2)
        while lo<hi:
            mid=(lo+hi)//2
            if mid**r>2*P: hi=mid
            else: lo=mid+1
        B=lo
        assert r*B**(r-1)<=g_lower//k
        C['budget_examples']+=1

print(json.dumps(C,indent=2,sort_keys=True))
