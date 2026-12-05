"""Verify the sharp same-parity obstruction for every odd prime pair through 97."""

from itertools import combinations
from math import isqrt
from pathlib import Path
import importlib.util
import json

loader = importlib.util.spec_from_file_location("matched_cover", Path(__file__).with_name("matching.py"))
matching = importlib.util.module_from_spec(loader)
loader.loader.exec_module(matching)


def main():
    primes = [p for p in range(3, 98, 2) if all(p % d for d in range(2, isqrt(p) + 1))]
    cases = direct = 0
    for p, q in combinations(primes, 2):
        u, v, w, x = 0, 2 * (q - p), 2 * p, 2 * q
        sites = {u, v, w, x}
        assert len(sites) == 4
        first = {frozenset(edge) for edge in combinations(sites, 2) if (edge[1] - edge[0]) % p == 0}
        second = {frozenset(edge) for edge in combinations(sites, 2) if (edge[1] - edge[0]) % q == 0}
        assert first == {frozenset((u,w)), frozenset((v,x))}
        assert second == {frozenset((u,x))}
        result = matching.matching(sites, [p, q])
        assert result["maximum_covered"] == 3 and result["sum_of_single_prime_capacities"] == 4
        for removed in sites:
            assert matching.matching(sites - {removed}, [p,q])["complete"]
        if q <= 31:
            assert matching.direct_maximum(sites, [p,q]) == 3
            direct += 1
        cases += 1
    print(json.dumps({"prime_pairs_through_97": cases, "direct_cartesian_replays_through_31": direct,
                      "maximum_covered": 3, "all_four_deletions_coverable": True,
                      "sharp_same_parity_diameter": "2*q"}, indent=2))


if __name__ == "__main__":
    main()
