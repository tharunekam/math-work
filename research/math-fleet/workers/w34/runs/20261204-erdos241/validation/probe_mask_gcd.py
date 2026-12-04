"""Compare true reciprocal gcd degrees in small B3 masks; no asymptotic claim."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations_with_replacement
from math import gcd
import sys

import sympy as sp


def mod2_gcd_deg(f, g):
    while g:
        dg = g.bit_length()
        while f and f.bit_length() >= dg:
            f ^= g << (f.bit_length() - dg)
        f, g = g, f
    return f.bit_length()-1


def discover(n):
    x = sp.symbols("x")
    counts = Counter()
    mod2discard, checks, above_half = 0, 0, []
    best = defaultdict(lambda: (Fraction(0), (), 0))
    def rec(a, sums2, sums3, bits):
        nonlocal mod2discard, checks
        d = a[-1]
        if len(a) >= 3 and reduce(gcd, a)==1:
            k = len(a)
            counts[k] += 1
            rb = sum(1 << (d-j) for j in a)
            upper = mod2_gcd_deg(bits, rb)
            if Fraction(upper,d) <= best[k][0] and 2*upper<d:
                mod2discard += 1
            else:
                p=sp.Poly.from_dict({(j,):1 for j in a}, (x,), domain=sp.ZZ)
                rp=sp.Poly.from_dict({(d-j,):1 for j in a}, (x,), domain=sp.ZZ)
                g=p.gcd(rp).degree()
                checks+=1
                if Fraction(g,d)>best[k][0]:
                    best[k]=(Fraction(g,d),a,g)
                if 2*g>=d:
                    above_half.append((a,g))
        for b in range(d+1, n+1):
            new=(tuple(b+s for s in sums2)+tuple(2*b+j for j in a)+(3*b,))
            if len(set(new))<len(new) or any(j in sums3 for j in new):
                continue
            rec(a+(b,),sums2|{b+j for j in a}|{2*b},sums3|set(new), bits|(1<<b))
    rec((0,),{0},{0},1)
    print("diameter_cap",n,"primitive_counts",dict(sorted(counts.items())))
    print("max_gcd_ratios",dict(sorted(best.items())))
    print("exact_gcd_checks",checks,"certified_mod2_prunes",mod2discard)
    print("ge_half_count",len(above_half),"examples",above_half[:12])


if __name__=="__main__":
    discover(int(sys.argv[1]) if len(sys.argv)>1 else 48)
