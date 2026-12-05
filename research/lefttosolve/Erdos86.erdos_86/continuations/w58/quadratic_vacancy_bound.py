"""Exact finite checks for the quadratic pair identity and vacancy bounds."""
from itertools import combinations


def polynomials(n):
    sites = 1 << n
    monomials = [0] + [1 << i for i in range(n)]
    monomials += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    tables = [0]
    for mask in monomials:
        term = sum(1 << x for x in range(sites) if x & mask == mask)
        tables += [v ^ term for v in tables]
    return tables


def pair_audit(d, only_balanced):
    outside = 1 << d
    mask = (1 << outside) - 1
    rows = []
    for row in polynomials(d + 1):
        zero, one = row & mask, row >> outside
        bias = 2*outside - 2*row.bit_count()
        if only_balanced and bias:
            continue
        rows.append((zero, one, zero & one, ~(zero | one) & mask, zero ^ one, bias))
    passed = balanced = positive = 0
    for z1, o1, yes1, no1, delta1, bias1 in rows:
        for z2, o2, yes2, no2, delta2, bias2 in rows:
            if yes1 & yes2:
                continue
            n_empty = (no1 & no2).bit_count()
            corr1 = 2*outside - 2*((z1 ^ delta2).bit_count() + (o1 ^ delta2).bit_count())
            corr2 = 2*outside - 2*((z2 ^ delta1).bit_count() + (o2 ^ delta1).bit_count())
            assert 8*n_empty == bias1 + bias2 + corr1 + corr2
            passed += 1
            if not bias1 and not bias2:
                assert 4*n_empty <= outside
                balanced += 1
                positive += bool(n_empty)
    return passed, balanced, positive


def block_parity_audit():
    # Four own-block states and a single opposite-block parity give
    # 8-entry rows. Check actual independence on all 4-by-4 exterior states.
    rows = range(256)
    feasible = vacants = 0
    for f in rows:
        for g in rows:
            filled = empty = 0
            for x in range(4):
                y0 = (f >> (2*x)) & 3
                for y in range(4):
                    x0 = (g >> (2*y)) & 3
                    filled += y0 == 3 and x0 == 3
                    empty += y0 == 0 and x0 == 0
            if filled:
                continue
            has_f = any(((f >> (2*x)) & 3) == 3 for x in range(4))
            has_g = any(((g >> (2*y)) & 3) == 3 for y in range(4))
            assert not (has_f and has_g)
            # Each density is row.bit_count()/8 and there are 16 states.
            assert empty <= 4*(max(0, 4-f.bit_count()) + max(0, 4-g.bit_count()))
            feasible += 1
            vacants += bool(empty)
    return feasible, vacants


if __name__ == "__main__":
    for outside_dimension in range(4):
        only_balanced = outside_dimension == 3
        checked, balanced, positive = pair_audit(outside_dimension, only_balanced)
        print("outside dimension", outside_dimension, "square-free quadratic pairs", checked,
              "balanced", balanced, "positive balanced vacancy", positive)
    checked, positive = block_parity_audit()
    print("separated-block truth-table pairs", checked, "positive vacancy", positive)
