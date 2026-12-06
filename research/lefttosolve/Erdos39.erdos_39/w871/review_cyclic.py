"""Independent cyclic ruler bounds, exact small examples, and a first-moment limit."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, isqrt, prod


P = 214495485790429
FIRST = 72


def quota(j):
    # Binary search with the squared integer inequality, including exact equality.
    lo, hi = 0, 1 << ((j + 1) // 2)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid * mid * (j + 2) ** 4 >= 1 << j:
            hi = mid
        else:
            lo = mid
    assert lo * lo * (j + 2) ** 4 < 1 << j <= hi * hi * (j + 2) ** 4
    return hi


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def independence_bound(vertices, edges):
    if not vertices:
        return 0
    return max(vertices - edges, ceil_fraction(Fraction(vertices ** 2, vertices + 2 * edges)))


def prime_check(n, witness, factors):
    assert prod(factors) == n - 1
    for q in set(factors):
        assert q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))
    assert pow(witness, n - 1, n) == 1
    assert all(gcd(n, pow(witness, (n - 1) // q, n) - 1) == 1 for q in set(factors))


def certificate():
    counts = [quota(j) for j in range(121)]
    modulus = P * (P - 1)
    edges = sum(comb(k, 2) for k in counts[:FIRST])
    narrow = [j for j in range(FIRST, 120) if (1 << j) < modulus]
    wide = [j for j in range(FIRST, 120) if (1 << j) >= modulus]
    vertices = P - 1
    margins = []
    for j in narrow + list(reversed(wide)):
        arc = min(1 << j, modulus)
        independent = independence_bound(vertices, edges)
        average = Fraction(arc * independent, modulus)
        assert ceil_fraction(average) >= counts[j]
        margins.append((average / (counts[j] - 1) - 1, j, ceil_fraction(average) - counts[j]))
        vertices -= counts[j]
        assert vertices >= 0
    assert len(narrow) + len(wide) == 48 and wide[0] == 96
    assert vertices == 16191701246863 and edges == 88234131281658
    margin, j, extra = min(margins)
    assert j == 72 and margin > Fraction(327, 10000)
    print(f'119 passed: first full arc {wide[0]}, D={edges:,}, {vertices:,} unused vertices.')
    print(f'Least relative margin at j={j}: {margin}; guaranteed extra marks there={extra:,}.')
    print(f'Largest block={counts[119]:,}; all 120 blocks have {sum(counts[:120]):,} marks.')


def small_rulers():
    wrapped, checked_pairs = 0, 0
    for p in (5, 7, 11, 13, 17, 19, 23):
        modulus = p * (p - 1)
        g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p - 1)}) == p - 1)
        marks = [i + (p - 1) * ((i - pow(g, i, p)) % p) for i in range(p - 1)]
        assert all(x % p == pow(g, i, p) and x % (p - 1) == i for i, x in enumerate(marks))
        directed = {(x - y) % modulus for x in marks for y in marks if x != y}
        assert directed == {r for r in range(modulus) if r % p and r % (p - 1)}
        assert len(directed) == (p - 1) * (p - 2)
        forbidden = {1, 2, 3, 6, 9, modulus - 1, modulus // 2, modulus}
        bad = [0] * len(marks)
        for i, j in combinations(range(len(marks)), 2):
            if any((marks[i] - marks[j] - sign * d) % modulus == 0
                   for d in forbidden for sign in (-1, 1)):
                bad[i] |= 1 << j
                bad[j] |= 1 << i
        assert sum(b.bit_count() for b in bad) <= 2 * len(forbidden)

        @lru_cache(maxsize=None)
        def maximum_independent(mask):
            if not mask:
                return 0
            bit = mask & -mask
            i = bit.bit_length() - 1
            without = maximum_independent(mask ^ bit)
            with_i = bit | maximum_independent(mask & ~(bit | bad[i]))
            return max((without, with_i), key=int.bit_count)

        remaining = (1 << len(marks)) - 1
        seen_gaps = set()
        for width in (modulus // 3, modulus // 2, modulus - 1, modulus):
            if not remaining:
                break
            independent = maximum_independent(remaining)
            vertices = [i for i in range(len(marks)) if independent & (1 << i)]
            lower = independence_bound(remaining.bit_count(), len(forbidden))
            assert len(vertices) >= lower
            arcs = [sorted(((marks[i] - start) % modulus, i) for i in vertices
                           if (marks[i] - start) % modulus < width) for start in range(modulus)]
            assert sum(map(len, arcs)) == width * len(vertices)
            winner = max(range(modulus), key=lambda t: (len(arcs[t]), t + width > modulus))
            assert len(arcs[winner]) >= ceil_fraction(Fraction(width * lower, modulus))
            wrapped += winner + width > modulus
            selected = arcs[winner][:3]
            new_gaps = [b - a for (a, _), (b, _) in combinations(selected, 2)]
            assert len(new_gaps) == len(set(new_gaps))
            assert not (set(new_gaps) & (seen_gaps | forbidden))
            seen_gaps.update(new_gaps)
            checked_pairs += len(new_gaps)
            for _, i in selected:
                remaining &= ~(1 << i)
    assert wrapped > 0 and checked_pairs > 0
    print(f'Seven explicit CRT rulers checked, including {wrapped} wrapping winning arcs and '
          f'{checked_pairs} selected within-block gaps.')


def first_moment_limit():
    # Limits the vertices-minus-edges argument for a single CRT ruler starting at 72.
    # It makes no upper-bound claim about the actual maximum independent set in an arc.
    b = 1 << FIRST
    counts = [quota(j) for j in range(121)]
    min_vertices = sum(counts[FIRST:])
    d_count = sum(comb(k, 2) for k in counts[:FIRST])
    assert min_vertices > 2 * d_count + 1
    max_old_gap = (1 << (FIRST - 1)) - 1
    # Among nonzero residues, the CRT ruler misses precisely the two divisibility classes.
    missing = max_old_gap // min_vertices + max_old_gap // (min_vertices + 1)
    # At most floor(k^2/4) pairs of a k-point subset cross any internal unit cut.
    distance_sum_bound = sum((k // 2) * (k - k // 2) * ((1 << j) - 1)
                             for j, k in enumerate(counts[:FIRST]))
    # For v >= min_vertices, (v-D)/(v(v+1)) decreases: cross-multiplication
    # gives (v+2)(v-D) - v(v+1-D) = v-2D >= 0. All other terms decrease too.
    upper = Fraction(b * (min_vertices - d_count + missing) + distance_sum_bound,
                     min_vertices * (min_vertices + 1))
    assert ceil_fraction(upper) == 12522624 < counts[FIRST] == 12549211
    print(f'120 limitation for window-average vertices minus edges: even at v={min_vertices:,}, '
          f'certifiable count <= {ceil_fraction(upper):,} versus {counts[FIRST]:,} needed at 72.')


def two_stage_120():
    q, width = 34153843, 368781712411557
    prime_check(q, 2, [2, 3, 109, 52223])
    stages = [71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 42,
              57, 56, 43, 55, 44, 54, 45, 53, 52, 46, 51, 47, 50, 49, 48]
    assert sorted(stages) == list(range(42, 72))
    remaining = q - 1
    modulus = q * remaining
    forbidden = sum(comb(quota(j), 2) for j in range(42))
    smallest_extra = None
    for j in stages:
        arc = min(modulus, width + 1, 1 << j)
        lower = ceil_fraction(Fraction(arc * independence_bound(remaining, forbidden), modulus))
        assert lower >= quota(j) and arc - 1 <= width and arc <= 1 << j
        extra = (lower - quota(j), j)
        smallest_extra = min(smallest_extra, extra) if smallest_extra is not None else extra
        remaining -= quota(j)
    assert remaining == 669688 and forbidden == 716791

    p = 371000000000057
    prime_check(p, 3, [2, 2, 2, 7, 17, 389705882353])
    h = (p - 1) // 2
    assert p % 4 == 1 and width < p
    zero_count, center_count = quota(72), quota(73)
    t0 = -(center_count // 2)
    t1 = t0 + center_count - 1
    residue0 = (3 * p + 1) // 4
    last = zero_count - 1
    assert last ** 2 <= h and p * last + last ** 2 < 1 << 72
    assert 0 <= last < h + t0 <= h + t1 < p and t0 <= 0 <= 1 <= t1
    assert 4 * residue0 == 3 * p + 1 and pow(h, 2, p) == residue0
    assert 0 < residue0 - h and residue0 + max(t0 * (t0 - 1), t1 * (t1 - 1)) < p
    assert 0 <= p * (t1 - t0) + t1 * (t1 - 1) - t0 * (t0 - 1) < 1 << 73
    assert p + 2 * t0 > width and 2 * p - h > width

    first_wide = (p * (p - 1) + h).bit_length()
    start = zero_count
    for j in range(74, first_wide):
        stop = start + 2 * quota(j) - 2
        assert 2 * stop + 1 <= h and stop < h + t0
        assert p * (stop - start) + h < 1 << j
        start = stop + 1
    reserved = start + center_count
    capacity = (p - 1) // 4 - reserved
    loads = [0] * 4
    for j in range(120, first_wide - 1, -1):
        i = min(range(4), key=loads.__getitem__)
        loads[i] += quota(j)
    assert max(loads) <= capacity and sum(loads) == sum(quota(j) for j in range(first_wide, 121))
    assert first_wide == 97 and reserved == 210893588283 and capacity == 92539106411731
    assert max(loads) == 77460461207125 and sum(map(quota, range(121))) == 275764279238006
    print(f'120 alternate construction passed: {remaining:,} ranks left by cyclic prefix, '
          f'least prefix surplus {smallest_extra[0]:,} marks at j={smallest_extra[1]}, '
          f'final parity-bin slack {capacity-max(loads):,}.')


if __name__ == '__main__':
    prime_check(P, 2, [2, 2, 3, 3, 17, 350482819919])
    certificate()
    small_rulers()
    first_moment_limit()
    two_stage_120()
