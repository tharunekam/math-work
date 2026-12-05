from sympy import primerange
from math import log
from collections import defaultdict
total = 0
for ell in (5,7,11):
    primes = [p for p in primerange(7,2000) if p != ell]
    total += len(primes)
    groups = defaultdict(list)
    for p in primes:
        found = None
        for L in range(1,100):
            for a in range(-L,L+1):
                for b in range(-L,L+1):
                    if max(abs(a),abs(b)) != L:
                        continue
                    if pow(2,a,p)*pow(ell,b,p)%p == 1:
                        found = (a,b)
                        break
                if found:
                    break
            if found:
                break
        assert found
        a,b = found
        d = abs(2**max(a,0)*ell**max(b,0)-2**max(-a,0)*ell**max(-b,0))
        assert d and d%p == 0
        groups[1 << (L.bit_length()-1)].append(p)
    for L,ps in groups.items():
        product = 1
        for a in range(-2*L+1,2*L):
            for b in range(-2*L+1,2*L):
                if not (a or b):
                    continue
                product *= abs(2**max(a,0)*ell**max(b,0)-2**max(-a,0)*ell**max(-b,0))
        for p in ps:
            assert product%p == 0
    print(ell,len(primes),{L:(len(ps),round(sum(log(p) for p in ps),2)) for L,ps in sorted(groups.items())})
assert total == 898
