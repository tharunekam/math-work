"""Exercise the strict group-lifting union bound when prime periods share factors."""
from collections import Counter
from itertools import product
from math import gcd, lcm
import json

from independent_peel import fib_pair, period


def shift(s, t, p):
    return (fib_pair(s, p)[0] + fib_pair(t, p)[0] ** 2) % p


def main():
    # The preceding group has no retained primes, so L fixes the indices mod 6.
    primes = (7, 23)
    L = 6
    ds = [period(p) // gcd(period(p), L) for p in primes]
    K = lcm(*ds)
    assert ds == [8, 8] and K == 8
    bound = []
    strong_dependence = None
    for s, t in product(range(2, 8), repeat=2):
        coords = [(s + L * u, t + L * v) for u, v in product(range(K), repeat=2)]
        pair_counts = Counter(tuple(shift(i, j, p) for p in primes) for i, j in coords)
        counts = [Counter() for _ in primes]
        for row, count in pair_counts.items():
            for i, value in enumerate(row):
                counts[i][value] += count
        bound.append(sum(max(c.values()) for c in counts))
        for a, b in product(*(range(p) for p in primes)):
            ca, cb = counts[0][a], counts[1][b]
            union = ca + cb - pair_counts[a, b]
            assert union <= ca + cb <= bound[-1]
            assert (ca + cb >= K * K or union < K * K)
            if union * K * K > (ca + cb) * K * K - ca * cb:
                strong_dependence = dict(s=s, t=t, a=a, b=b, hits_7=ca, hits_23=cb,
                                         hits_both=pair_counts[a, b], hits_union=union)
    assert strong_dependence is not None

    # If L already contains T_3, the coset has just one row. With target residue
    # 2 at p=3, the otherwise surviving base s=t=2 is lost at every possible lift.
    L = lcm(6, period(7))
    assert L == 48 and period(3) == 8 and L % period(3) == 0
    assert shift(2, 2, 7) != 0 and shift(2, 2, 3) == 2
    assert all(shift(2 + L * u, 2 + L * v, 3) == 2 for u, v in product(range(8), repeat=2))
    print(json.dumps({
        "shared_orbit_lengths": ds, "joint_grid": K * K, "tested_base_cosets": len(bound),
        "tested_residue_pairs": len(bound) * primes[0] * primes[1],
        "maximum_sum_of_slice_maxima_on_a_fixed_base": max(bound),
        "example_disproving_independent_product": strong_dependence,
        "equality_can_block_every_lift": {"retained_prime": 7, "added_prime": 3,
            "retained_target": 0, "added_target": 2, "stride": L, "base_indices": [2, 2]},
    }, indent=2))


if __name__ == "__main__":
    main()
