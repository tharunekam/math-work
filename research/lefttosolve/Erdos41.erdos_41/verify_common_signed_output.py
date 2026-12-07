"""Exact finite checks for the common-output bounds in CommonSignedOutputMoments.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from random import Random
import json


def is_bh(row, h):
    values = {sum(xs) for xs in combinations_with_replacement(row, h)}
    return len(values) == len(tuple(combinations_with_replacement(row, h)))


def primitive_histogram(row, masks, signs):
    histogram = Counter()
    records = 0
    for xs in product(*(masks[j] for j in range(len(signs)))):
        pos = {x for x, sign in zip(xs, signs) if sign > 0}
        neg = {x for x, sign in zip(xs, signs) if sign < 0}
        if pos.isdisjoint(neg):
            histogram[sum(x * sg for x, sg in zip(xs, signs))] += 1
            records += 1
    return histogram, records


def rows_and_fibres():
    rng = Random(773)
    out = {}
    for h, row in [(2, (0, 3, 7, 12, 20)), (3, (0, 3, 8, 26, 43, 107, 161)),
                   (4, (0, 1, 5, 25, 125, 625))]:
        assert is_bh(row, h)
        checks = assignments = 0
        for r in range(h + 1, 2*h):
            for pos_count in range(r + 1):
                signs = [1] * pos_count + [-1] * (r - pos_count)
                for _ in range(16):
                    rng.shuffle(signs)
                    masks = [rng.sample(row, rng.randrange(1, min(4, len(row)) + 1)) for _ in signs]
                    n = sorted(map(len, masks))
                    hist, rec = primitive_histogram(row, masks, signs)
                    assert max(hist.values(), default=0) <= factorial(h) * prod(n[:r-h])
                    assert sum(hist.values()) <= prod(n)
                    assignments += rec
                    checks += 1
        out[h] = {"mask_and_sign_cases": checks, "primitive_records_counted": assignments}
    return out


def exponent_sweep():
    rng = Random(9341)
    rows = {}
    for h in range(2, 9):
        n = 0
        min_margin = None
        for _ in range(20000):
            deficits, remaining = [], 2*h
            while remaining:
                v = rng.randint(1, min(remaining, h - 1))
                deficits.append(v)
                remaining -= v
            groups = [sorted(rng.randrange(33) for _ in range(2*h-v)) for v in deficits]
            xs = [sum(x[:-h]) for x in groups]
            ys = [sum(x[-h:]) for x in groups]
            lo = min(ys)
            # Twice the original negative exponent, then multiplied by h.
            lhs = h*(sum(ys) - sum(xs) - 2*lo)
            # Expanded form, times h.
            rhs = sum((len(group)-h)*y-h*x for group, x, y in zip(groups, xs, ys))
            rhs += sum(d*(y-lo) for d, y in zip(deficits, ys))
            width = max(max(g) for g in groups)-min(min(g) for g in groups)
            assert lhs == rhs and rhs >= width
            min_margin = rhs-width if min_margin is None else min(min_margin, rhs-width)
            n += 1
        rows[h] = {"checked_tuples_of_groups": n, "minimum_observed_scaled_loss_margin": min_margin}
    return rows


def demonstrate_disjoint():
    # Each gadget has one signed dependency with output 1. All powers start at 32^1
    # so that the common small displacement is independent of the large digit tags.
    row, groups, index = [], [], 1
    for r in [4]*3 + [5]*6:
        anchors = [32**i for i in range(index, index+r-1)]
        index += r-1
        minus = anchors[0]
        plus = anchors[1:]
        final = sum(plus)-minus-1
        support = [*plus, minus, final]
        assert len(set(support)) == r and final>0 and sum(plus)-(minus+final) == 1
        row.extend(support)
        groups.append(support)
    assert len(row) == len(set(row)) == 42
    assert is_bh(row, 3)
    assert all(a-b!=1 for a in row for b in row)
    return {"sites": len(row), "ordinary_triples": len(tuple(combinations_with_replacement(row,3))),
            "common_positive_output": 1, "pair_comparison_groups": 3, "quintic_groups": 6,
            "pairwise_disjoint_across_both_families": True}


if __name__ == "__main__":
    print(json.dumps({"signed_fibre_check": rows_and_fibres(),
                      "dyadic_cover_check": exponent_sweep(),
                      "disjoint_gadget": demonstrate_disjoint()}, indent=2))
