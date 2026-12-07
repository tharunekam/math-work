"""Verify the radical residues and exact coordinate identities without floating point."""
from fractions import Fraction
from itertools import combinations
from math import prod, isqrt
import json


def check(size):
    m = size - 1
    H = 4**m + 3
    X = [4**i for i in range(1,m+1)]
    B = [2*H*t-t*t-2 for t in X]
    assert len(set(X)) == m and all(b > 0 and b % 8 == 6 for b in B)
    for t,b in zip(X,B):
        assert (t-H)**2+b == H*H-2
        # (t-sqrt(2))^2+b, expressed in the basis (1,sqrt(2)).
        assert (t*t+2+b, -2*t) == (2*H*t, -2*t)
    for k in range(m+1):
        for S in combinations(B,k):
            n = prod(S)
            val = 0
            while n % 2 == 0:
                val += 1
                n //= 2
            assert val == k and n % 4 == pow(3,k,4)
            if k % 2:
                assert n % 4 == 3
            candidate = Fraction(prod(S),2)
            assert not (isqrt(candidate.numerator)**2 == candidate.numerator
                        and isqrt(candidate.denominator)**2 == candidate.denominator)
    return {"sites": size, "radicand_subsets_checked": 2**m,
            "smallest_radicand": min(B), "largest_radicand": max(B)}


if __name__ == "__main__":
    rows = [check(n) for n in range(5,15)]
    print(json.dumps({"rows": rows, "total_subsets": sum(row["radicand_subsets_checked"] for row in rows)},indent=2))
