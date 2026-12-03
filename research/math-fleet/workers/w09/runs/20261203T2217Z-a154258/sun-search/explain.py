"""Give all valid (p,s,t) representations and factor every rejected odd-odd pair."""
import json
import sys
from math import isqrt


def factor_or_self(n):
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return d
    return n


def explain(n):
    assert n >= 5 and n % 2 == 1
    fib = [0, 1]
    while fib[-1] <= n:
        fib.append(fib[-1] + fib[-2])
    admissible = []
    witnesses = []
    rejections = []
    for s in range(2, len(fib)):
        for t in range(2, len(fib)):
            a, b = fib[s], fib[t]
            p = n - a - b*b
            if p < 3 or a % 2 == 0 or b % 2 == 0:
                continue
            admissible.append((s, t))
            d = factor_or_self(p)
            if d == p:
                witnesses.append(dict(s=s, t=t, F_s=a, F_t=b, p=p))
            else:
                assert 1 < d < p and p % d == 0
                rejections.append(dict(s=s,t=t,p=p,factor=d))
    data = dict(n=n, admissible_pairs=len(admissible), count=len(witnesses), witnesses=witnesses)
    if not witnesses:
        data['composite_certificates'] = rejections
    return data


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        print(json.dumps(explain(int(arg)), separators=(',',':')))
