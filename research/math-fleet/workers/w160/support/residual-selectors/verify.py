"""Check the centers, their optimal masks, and the uniform real-capacity margin.

Usage: python3 -I verify.py /path/to/original/vega16
The Lean source must be in the same directory as this script.
"""
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent


def bits(m):
    while m:
        p = m & -m
        yield p.bit_length() - 1
        m ^= p


def optimum_energies(positive, neighbors):
    """Work at denominator twice the sum so each half has integral mass."""
    n = len(positive)
    full = (1 << n) - 1
    target = sum(positive)
    coords = [2*w for w in positive]
    mass = [0] * (full + 1)
    energy = [0] * (full + 1)
    for s in range(1, full + 1):
        bit = s & -s
        i = bit.bit_length() - 1
        prev = s ^ bit
        mass[s] = mass[prev] + coords[i]
        energy[s] = energy[prev] + 2 * coords[i] * mass[prev & neighbors[i]]
    best = None
    best_pair = None
    for s in range(full + 1):
        missing = target - mass[s]
        if missing < 0:
            continue
        for j in bits(full ^ s):
            if missing <= coords[j]:
                cost = energy[s] + 2 * missing * mass[s & neighbors[j]]
                if best is None or cost < best:
                    best = cost
                complement = full ^ (s | (1 << j))
                other = energy[complement] + 2 * (coords[j] - missing) * mass[complement & neighbors[j]]
                combined = cost + other
                if best_pair is None or combined < best_pair:
                    best_pair = combined
    assert best is not None and best_pair is not None
    return Fraction(best, (2 * target)**2), Fraction(best_pair, (2 * target)**2)


def main():
    graph = json.loads((Path(sys.argv[1]) / "graph-audit.json").read_text())
    witnesses = dict(json.loads((HERE.parent / "thirteen-obstructions/witnesses.json").read_text()))
    source = (HERE / "ResidualSelectors.lean").read_text()
    pairs = re.findall(r"⟨(\d+), #\[([0-9, ]+)\]⟩", source)
    catalog = [(int(d), tuple(map(int, nums.split(",")))) for d, nums in pairs]
    pair_source = (HERE / "ResidualPairs.lean").read_text()
    pair_rows = re.findall(r"⟨(\d+), #\[([0-9, ]+)\], #\[([0-9, ]+)\]⟩", pair_source)
    pair_catalog = [(int(d), tuple(map(int, left.split(","))), tuple(map(int, right.split(","))))
                    for d, left, right in pair_rows]
    assert len(set(pair_catalog)) == len(pair_catalog) == 524
    mapping = json.loads((HERE / "origins.json").read_text())
    assert len(catalog) == len(set(catalog)) == 485
    assert len(mapping) == len(witnesses) == 524
    visited = set()
    margins = []
    pair_margins = []
    for case, (m, block, index, saturated, pivot, pair_mask, pair_pivot) in enumerate(mapping):
        assert 0 <= block < 5 and 0 <= index < 97
        pos = witnesses.pop(m)
        active = list(bits(m))
        assert saturated & ~m == 0 and pivot in active and not (saturated >> pivot & 1)
        den, nums = catalog[97*block + index]
        assert len(nums) == 16 and den > 0 and reduce(gcd, nums, den) == 1
        D = sum(pos)
        w = [0]*16
        for i, n in zip(active, pos, strict=True):
            w[i] = n
        selected = [n if saturated >> i & 1 else 0 for i, n in enumerate(w)]
        residual = D - 2*sum(selected)
        assert 0 <= residual <= 2*w[pivot]
        raw = [2*n for n in selected]
        raw[pivot] = residual
        assert all(v*den == n*(2*D) for v, n in zip(raw, nums, strict=True))
        assert 2*sum(nums) == den
        Q = 2*sum(nums[a]*nums[b] for a,b in graph["edges"])
        score = Fraction(Q, den**2)
        local = {v:i for i,v in enumerate(active)}
        neighbors = [0]*len(active)
        for a, b in graph["edges"]:
            if a in local and b in local:
                neighbors[local[a]] |= 1 << local[b]
                neighbors[local[b]] |= 1 << local[a]
        optimum, pair_optimum = optimum_energies(pos, neighbors)
        assert score == optimum
        pair_den, left, right = pair_catalog[case]
        assert len(left) == len(right) == 16
        assert 2 * sum(left) == 2 * sum(right) == pair_den
        assert pair_mask & ~m == 0 and pair_pivot in active and not (pair_mask >> pair_pivot & 1)
        r = D - 2 * sum(w[i] for i in bits(pair_mask))
        assert 0 <= r <= 2 * w[pair_pivot]
        expected = [2 * w[i] if pair_mask >> i & 1 else r if i == pair_pivot else 0 for i in range(16)]
        assert all(2*D*u == pair_den*x for u, x in zip(left, expected, strict=True))
        assert all(D*(u+v) == pair_den*x for u, v, x in zip(left, right, w, strict=True))
        pair_score = Fraction(2 * sum(left[a]*left[b] + right[a]*right[b] for a,b in graph['edges']), pair_den**2)
        assert pair_score == pair_optimum
        pair_margins.append(Fraction(2, 25) - pair_score)
        margins.append(Fraction(1, 25) - score)
        visited.add(97*block + index)
    assert not witnesses and visited == set(range(485))
    assert min(margins) == Fraction(19, 6400)
    assert max(margins) == Fraction(2859, 96800)
    assert min(pair_margins) == Fraction(21, 5120)
    print(json.dumps(dict(rational_centers=524, distinct_selectors=485, exact_extreme_mask_optima=524,
        distinct_complementary_pairs=524, exact_pair_optima=524, uniform_combined_energy_ceiling="1943/25600",
        uniform_pair_l1_radius=str(2*min(pair_margins)),
        uniform_energy_ceiling="237/6400", uniform_retention_margin=str(min(margins)),
        largest_retention_margin=str(max(margins))), indent=2))


if __name__ == "__main__":
    main()
