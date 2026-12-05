"""Recheck the gap-four numerator identity and folded six-input witnesses."""
from math import gcd
from pathlib import Path
import runpy

h = runpy.run_path(str(Path(__file__).with_name('rational-pair-check.py')))
mul = h['polynomial_mul']


def delta_one(j):
    # (X+1)^j + X^j in characteristic two has proper submasks as its monomials.
    submask = j
    ans = 0
    while submask:
        submask = (submask-1) & j
        ans |= 1 << submask
    return ans


def main():
    count = 0
    for a in range(3, 2049, 2):
        b = a + 4
        assert delta_one(b) == (delta_one(a) << 4) ^ (delta_one(a) ^ (1 << a))
        hi = (a & ~1) & -(a & ~1)
        assert hi > 1 and a & (hi+1) == hi+1
        count += 1
    total = good = six = 0
    for n in range(4, 15, 2):
        q = 1 << (n//2)
        mod = q*q - 1
        exp, log = h['field_table'](n)
        def power(x, k):
            return exp[log[x]*k % mod] if x else 0
        for a in range(3, 80, 2):
            b = a+4
            if gcd(a*b, mod) != 1:
                continue
            d = a*pow(b, -1, mod) % mod
            total += 1
            rows = {}
            for hlog in range(0, mod, q+1):
                t = exp[hlog]
                # Recover reciprocal roots from all ambient w separately below.
                rows[t] = set()
            for i in range(1, mod):
                w = exp[i]
                t = w ^ power(w,-1)
                if t not in rows:
                    continue
                x = power(1 ^ power(w,b), -1)
                y = power(x,d) ^ power(1^x,d)
                assert x not in (0,1)
                rows[t].add((x, y))
            grouped = {}
            for t, lifts in rows.items():
                assert len(lifts) == 2
                ((x,y),(x2,y2)) = lifts
                assert x^x2 == 1 and y == y2
                if y not in (0,1):
                    grouped.setdefault(y,[]).append((x,x2))
            for y, pairs in grouped.items():
                if len(pairs) >= 3:
                    points = set().union(*map(set,pairs[:3]))
                    assert len(points) == 6
                    assert all(power(x,d)^power(x^1,d)==y for x in points)
                    six += 1
            good += sum(len(lifts) for lifts in rows.values())
    print(f'{count} binomial identities and coefficient pairs; {total} unit exponent/field cases; '
          f'{good} folded input lifts; {six} distinct six-input fibres')
if __name__ == '__main__':
    main()
