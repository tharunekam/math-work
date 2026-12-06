"""Integer insertion witnesses for explicit cubic Bose--Chowla sets.

Run with Python 3.10+ and no dependencies. All outside targets are in
[0,q^3-2] outside the original set, including in the deletion counts.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt


def prime_factors(n):
    factors = []
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            factors.append(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        factors.append(n)
    return factors


def bose(q):
    assert q >= 5 and all(q % d for d in range(2, isqrt(q) + 1))
    modulus = q**3 - 1
    a, b = next((a, b) for a, b in product(range(1, q), repeat=2)
                if all((x**3 + a*x + b) % q for x in range(q)))

    def multiply(x, y):
        # Coefficients in F_q[T]/(T^3+a*T+b), constant term first.
        u, v, w = x
        r, s, t = y
        c3, c4 = v*t + w*s, w*t
        return ((u*r - b*c3) % q, (u*s + v*r - a*c3 - b*c4) % q,
                (u*t + v*s + w*r - a*c4) % q)

    one = (1, 0, 0)

    def power(x, n):
        value = one
        while n:
            if n % 2:
                value = multiply(value, x)
            x = multiply(x, x)
            n //= 2
        return value

    factors = prime_factors(modulus)
    generator = next(g for g in product(range(q), repeat=3)
                     if g != (0, 0, 0)
                     and all(power(g, modulus // p) != one for p in factors))
    marks = []
    value = one
    for exponent in range(modulus):
        if value[1:] == (1, 0):
            marks.append(exponent)
        value = multiply(value, generator)
    assert value == one and len(marks) == q
    assert len({sum(t) % modulus for t in combinations_with_replacement(marks, 3)}) == comb(q+2, 3)
    return marks, a, b, generator


def five_label_support(marks, modulus):
    """Bit y represents three positive and two negative distinct old marks."""
    h = modulus - 1
    bits = [[0] * 3 for _ in range(4)]
    bits[0][0] = 1
    for x in marks:
        # Negatives contribute h-x. The final exponent is y+2h. Descending
        # indices give each mark a single choice: unused, positive, or negative.
        for p in range(3, -1, -1):
            for n in range(2, -1, -1):
                if p:
                    bits[p][n] |= bits[p-1][n] << x
                if n:
                    bits[p][n] |= bits[p][n-1] << (h-x)
    return (bits[3][2] >> (2*h)) & ((1 << modulus)-1)


def direct_support(marks, modulus):
    bits = 0
    for five in combinations(marks, 5):
        total = sum(five)
        for u, v in combinations(five, 2):
            y = total - 2*(u+v)
            if 0 <= y < modulus:
                bits |= 1 << y
    return bits


def insertion_count(marks, holes):
    count = 0
    while holes:
        bit = holes & -holes
        y = bit.bit_length()-1
        triples = combinations_with_replacement([*marks, y], 3)
        count += len({sum(t) for t in triples}) == comb(len(marks)+3, 3)
        holes ^= bit
    return count


def four_deletions(marks, modulus):
    """Certify survival after all choices of four old labels to delete."""
    mark_set = set(marks)
    labeled = [(x, 1 << i) for i, x in enumerate(marks)]
    pairs = [(x+y, u|v) for (x, u), (y, v) in combinations(labeled, 2)]
    triples = {x+y+z: u|v|w for (x, u), (y, v), (z, w) in combinations(labeled, 3)}
    assert len(triples) == comb(len(marks), 3)

    def small_cover(supports, budget):
        # A hitting set must contain at least one mark from the first witness.
        if not supports:
            return True
        if budget == 0:
            return False
        first = supports[0]
        while first:
            bit = first & -first
            if small_cover([s for s in supports if not s & bit], budget-1):
                return True
            first ^= bit
        return False

    def has_packing(supports, needed):
        if needed == 1:
            return bool(supports)
        for i in range(len(supports)-needed+1):
            first = supports[i]
            rest = [s for s in supports[i+1:] if not s & first]
            if has_packing(rest, needed-1):
                return True
        return False

    greedy = extra_packing = exact_packing = branch_proof = vulnerable = 0
    for y in range(modulus):
        if y in mark_set:
            continue
        used = packed = 0
        for pair_sum, pair in pairs:
            if pair & used:
                continue
            triple = triples.get(y+pair_sum, 0)
            if triple and not triple & (used|pair):
                used |= pair|triple
                packed += 1
                if packed == 5:
                    break
        if packed == 5:
            greedy += 1
            continue
        supports = []
        for pair_sum, pair in pairs:
            triple = triples.get(y+pair_sum, 0)
            if triple and not triple & pair:
                supports.append(triple|pair)
        used = packed = 0
        for support in reversed(supports):
            if not support & used:
                used |= support
                packed += 1
                if packed == 5:
                    break
        if packed == 5:
            extra_packing += 1
        else:
            cover = small_cover(supports, 4)
            if has_packing(supports, 5):
                assert not cover
                exact_packing += 1
            elif cover:
                vulnerable += 1
            else:
                branch_proof += 1
    assert greedy+extra_packing+exact_packing == modulus-len(marks)
    print(f"  four-deletion targets: five packed greedily={greedy+extra_packing}, "
          f"five packed by search={exact_packing}, "
          f"no four-label cover by branching={branch_proof}, exposed={vulnerable}")


def run(q):
    m = q**3 - 1
    marks, a, b, g = bose(q)
    outside = ((1 << m)-1) ^ sum(1 << x for x in marks)

    def holes(kept):
        support = five_label_support(kept, m)
        if q <= 11:
            assert support == direct_support(kept, m)
        return outside & ~support

    intact = holes(marks)
    exposed = 0
    deletion_holes = Counter()
    deletion_insertions = Counter()
    for i in range(q):
        kept = marks[:i] + marks[i+1:]
        gaps = holes(kept)
        exposed |= gaps
        deletion_holes[gaps.bit_count()] += 1
        deletion_insertions[insertion_count(kept, gaps)] += 1
    print(f"q={q} M={m} poly=({a},{b}) g={g} outside={outside.bit_count()}")
    print(f"  intact holes={intact.bit_count()} insertions={insertion_count(marks, intact)}")
    print(f"  deletion holes={dict(sorted(deletion_holes.items()))} union={exposed.bit_count()}")
    print(f"  deletion insertions={dict(sorted(deletion_insertions.items()))}")
    if q == 43:
        four_deletions(marks, m)


if __name__ == "__main__":
    for prime in (7, 11, 19, 31, 43):
        run(prime)
