"""Compare the all-digit incidence certificate to the top-layer sieve.

Each even D <= limit is considered as a candidate exact true period of a
minimal full cover. The output reports a necessary condition only.
"""
from argparse import ArgumentParser
from functools import cache
from math import isqrt
import json

@cache
def top(q):
    lo, hi = 0, 1
    while 8000 * hi**3 < q**4:
        hi *= 2
    while lo + 1 < hi:
        m = (lo + hi)//2
        if 8000 * m**3 >= q**4:
            hi = m
        else:
            lo = m
    return max(hi, (q*q + (4*q+8)//3 - 1)//((4*q+8)//3))


scale = 16
threshold_sums = [0]


def lower_log(n):
    return (n**scale).bit_length()-1


def log_factorial(n):
    """Sum floor(16 log2(i)) for i=1..n by exact integer thresholds."""
    if n == 0:
        return 0
    last = lower_log(n)
    while len(threshold_sums) <= last:
        exponent = len(threshold_sums)
        target = 1 << exponent
        lo, hi = 0, 1 << ((exponent+scale-1)//scale)
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid**scale >= target:
                hi = mid
            else:
                lo = mid
        threshold_sums.append(threshold_sums[-1]+hi)
    return last*(n+1)-threshold_sums[last]


@cache
def strongest(q, exponent, improved):
    largest = 0
    best_h = 0
    # On dividing T by gcd(T,6), a positive normalized layer at 2 or 3
    # consumes one less valuation than the true state period.
    norm = exponent - (q in (2,3))
    for h in range(1, norm+1):
        H = h + (q in (2,3))
        span = exponent-H+1
        if not improved and (span != 1 or q < 7):
            continue
        k = (2+(q-1)*span)//2
        if q >= 7:
            k = max(k, top(q))  # every top-layer characteristic is included
        # p=5, T_5=20, is the sole exceptional characteristic at q=5.
        # Count it separately only at H=1, to obtain a safe lower product.
        small_exception = q == 5 and H == 1
        count = max(0,k-int(small_exception))
        spacing = 2*q**H-1 if q != 2 else 2**(H-1)-1
        # For q=2, T|p-1 or T|2(p+1) gives p=2^(H-1)m +/- 1.
        # Thus p_i >= (2^(H-1)-1) ceil(i/2). The factor 5 obeys this
        # bound whenever its T_5=20 lies in the binary layer.
        bits = (count*lower_log(spacing)
                + log_factorial(count//2)+log_factorial((count+1)//2))
        if small_exception and k:
            bits += lower_log(5)  # If no exceptional prime, all ordinary p>=9.
        # Need 2^bits >= G_D/G_(D/q^span). Both D and the denominator
        # are even; H>=2 at q=2 guarantees the latter remains even.
        v = q**span
        cutoff = 2000*v*(bits-3*scale)//(695*scale*(v-1))
        if cutoff > largest:
            largest, best_h = cutoff, H
    return largest, best_h


if __name__ == "__main__":
    # phi^1000 = F_1000 phi + F_999 < F_1002 < 2^695.
    a, b = 0, 1
    for _ in range(1002):
        a, b = b, a+b
    assert a < 2**695
    parser = ArgumentParser()
    parser.add_argument("limit", type=int)
    limit = parser.parse_args().limit
    factor = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if factor[p] == p:
            for j in range(p*p,limit+1,p):
                if factor[j] == j:
                    factor[j] = p
    old = new = 0
    added = []
    for d in range(2,limit+1,2):
        n = d
        exclusions = [False,False]
        while n>1:
            q = factor[n]
            e = 0
            while n%q == 0:
                n //= q
                e += 1
            for improved in (False,True):
                bound, H = strongest(q,e,improved)
                if d <= bound:
                    exclusions[improved] = True
                    if improved and not exclusions[False]:
                        witness = [q,e,H,bound]
        assert not exclusions[0] or exclusions[1]
        old += exclusions[0]
        new += exclusions[1]
        if exclusions[1] and not exclusions[0]:
            added.append([d,*witness])
    print(json.dumps({"fixed_log_scale":scale,"even_periods":limit//2,"top_only_exclusions":old,
                      "improved_exclusions":new,"additional":added}))
