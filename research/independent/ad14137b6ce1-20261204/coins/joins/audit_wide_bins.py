"""Independent direct checks for the wide-window residual moment recurrence."""
from collections import Counter
from itertools import product
from math import comb, isqrt
from hashlib import sha256
from pathlib import Path

from wide_bin_moments import high_pairs, moments, pair_stats


def compare_high_cost_pairs():
    checked = 0
    for n in range(1, 10):
        U = 1 << n
        for m in range(8):
            def high(q):
                if q < 0:
                    return m + 1
                return min(m + 1, q // U + (q % U).bit_count())
            direct = Counter((high(q), high(q + 1)) for q in range(-1, m*U + 1))
            direct.pop((m+1, m+1), None)
            assert direct == high_pairs(n,m), (n,m)
            checked += 1
    return checked


def compare_costed_block():
    checked = 0
    for w in range(1, 8):
        W = 1 << w
        for l in range(w):
            D = 1 << l
            for m in range(6):
                for a,b in product(range(m+2), repeat=2):
                    old = [int(t.bit_count()+a <= m) for t in range(W)]
                    new = [int(t.bit_count()+b <= m) for t in range(W)]
                    fields = old + new
                    endpoint = [sum(fields[x:x+W]) for x in range(0,W+1,D)]
                    bound = [max(u,v) for u,v in zip(endpoint,endpoint[1:])]
                    assert (sum(bound),sum(v*v for v in bound)) == pair_stats(l,w,m,a,b)
                    checked += 1
    return checked


def compare_integer_windows():
    checked = strict = 0
    for s in range(2, 11):
        B = 1 << s
        for m in range(7):
            prefix = [0]
            for e in range(m*B+1):
                prefix.append(prefix[-1]+int(e//B+(e%B).bit_count() <= m))
            def mass(x):
                return prefix[max(0,min(x,len(prefix)-1))]
            for w in range(1,s):
                W = 1 << w
                cov = {x:mass(x+W)-mass(x) for x in range(-W,m*B+W+1)}
                for l in range(w):
                    D = 1 << l
                    endpoint = []
                    halfopen = []
                    for x in range(-W,m*B+1,D):
                        endpoint.append(max(cov[x],cov[x+D]))
                        halfopen.append(max(cov[t] for t in range(x,x+D)))
                    assert all(a<=b for a,b in zip(halfopen,endpoint))
                    assert moments(s,m,l,w) == (sum(endpoint),sum(b*b for b in endpoint))
                    strict += halfopen != endpoint
                    checked += 1
    return checked, strict


def compare_cauchy():
    checked = 0
    for ws in ((0,1,3,5),(2,7,3,8),(0,0,1,12)):
        for ts in product(range(6),repeat=len(ws)):
            pairs = sum(comb(t,2) for t in ts)
            bad = (pairs+1)//2
            exact = sum(w*t for w,t in zip(ws,ts))
            allowed = sum(ws)+isqrt(4*bad*sum(w*w for w in ws))
            assert exact <= allowed
            checked += 1
    return checked


if __name__ == "__main__":
    print("high-cost histograms", compare_high_cost_pairs())
    print("signed block recurrences", compare_costed_block())
    print("wide windows and strict half-open examples", compare_integer_windows())
    print("integer occupancy inequalities", compare_cauchy())
    print("audited implementation", sha256(Path(__file__).with_name("wide_bin_moments.py").read_bytes()).hexdigest())
