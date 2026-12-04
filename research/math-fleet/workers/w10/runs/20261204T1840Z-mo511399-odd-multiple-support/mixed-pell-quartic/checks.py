from math import isqrt
from pell_fibers import factors, records


def brute(D, k, limit):
    pairs = set()
    for U in range(k+1, limit+1):
        n, r = divmod(U*U-k*k, D)
        if not r and isqrt(n)**2 == n:
            pairs.add((U,isqrt(n)))
    return pairs


for D in range(2,44):
    for k in range(1,12):
        assert set(records(D,k,factors(k),240)) == brute(D,k,240)
print('462 exact bounded Pell comparisons passed')
