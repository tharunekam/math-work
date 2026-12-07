"""Prove that two further ordinary primes cannot complete any of the 25 old cells."""
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json
import sys

from stripe_720_closed import checked_rows


def subset_indices(points, period):
    """Index bound for every subset, using all 2-by-2 difference minors."""
    indices = []
    for mask in range(1 << len(points)):
        chosen = [point for i, point in enumerate(points) if mask >> i & 1]
        h = period
        if len(chosen) >= 3:
            x, y = chosen[0]
            differences = [(u-x, v-y) for u, v in chosen[1:]]
            for (a,b), (c,d) in combinations(differences, 2):
                h = gcd(h, a*d-b*c)
        indices.append(h)
    return indices


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(1_000_000)
    folder = Path(__file__).resolve().parent
    read = lambda path: json.loads((folder/path).read_text())
    data = read("stripe-720-two-prime-obstruction.json")
    base = read(data["baseline"])
    A, m = int(base["modulus"]), int(base["seed"])
    tree = read("stripe-720-tree-density.json")["cases"]
    hulls = read("stripe-720-postsieve-hulls.json")["cases"]
    rows = read("stripe-720-density.json")["rows"]
    for stage in read("stripe-720-closed-cells.json")["extensions"]:
        rows += checked_rows(stage)
    rows += read("stripe-720-hierarchy.json")["extra_rows"]
    rows += [x["row"] for x in base["extensions"]]
    assert len(rows) == data["old_factors"] == 1431
    assert len(data["cases"]) == len(tree) == len(hulls) == data["old_cells"] == 25
    primes = [p for p, e, a, b, c, g in rows]
    assert len(set(primes)) == 1431 and all(A%p == 0 for p in primes)
    cache = {}
    used_scales = {}
    partitions = witnesses = 0
    for case, orig, hull in zip(data["cases"], tree, hulls, strict=True):
        assert case["anchor"] == orig["anchor"] == hull["anchor"]
        k,l,B,C,D = orig["source"]
        P = int(case["period"])
        periods = []
        for p,e,a,b,c,g in rows:
            h = gcd(e, gcd(a*B, a*C+b*D))
            if (c-a*k-b*l)%h == 0:
                periods.append(e//h)
        assert P == lcm(*periods) == int(hull["period"]) and P%2 == 0
        pts = [tuple(map(int,w)) for w in case["witnesses"]]
        assert len(pts) == len(set(pts)) == data["witnesses_per_cell"] == 9
        # Test the original integer terms at all old factors, with Fermat reduction.
        # Row primality and completeness are part of the baseline certificate.
        for u,v in pts:
            assert 0 <= u < P and 0 <= v < P
            x,y = k+B*u+C*v, l+D*v
            assert all((m%p*pow(2, x%(p-1), p)*pow(3, y%(p-1), p)+1)%p for p in primes)
        indices = subset_indices(pts, P)
        assert indices[-1] == 1  # the witnesses and their P-translates span the lattice
        end = len(indices)-1
        small = {min(indices[mask], indices[end^mask]) for mask in range(len(indices)//2)}
        assert max(small) == int(case["max_smaller_index"])
        used_scales.setdefault((B,C,D), set()).update(small)
        witnesses += len(pts)
        partitions += len(indices)//2
    for (B,C,D), scales in used_scales.items():
        # G_h divides G_j for h|j, so only maximal scales require a new integer gcd.
        for h in sorted(scales):
            if any(j != h and j%h == 0 for j in scales):
                continue
            N = (1 << (B*h))-1
            G = gcd(N, (pow(2, C*h, N)*pow(3, D*h, N))%N-1)
            while (f := gcd(G,A)) > 1:
                G //= f
            assert G == 1, ((B,C,D), h, G)
            cache[(B,C,D,h)] = True
    pencils = read("stripe-720-conditional-pencils.json")
    assert pencils["ordinary_primary_factors"] + pencils["conditional_factors"] == data["conditional_factors"] == 84202
    assert pencils["minimum_missing_directions_per_cell"] == data["minimum_unused_directions"] == 32
    print(f"{witnesses} actual witnesses, {partitions} unordered bipartitions, {len(cache)} complete generator gcds.")
    print("Two arbitrary fresh prime phases cannot close any of the 25 residual cells.")


if __name__ == "__main__":
    main()
