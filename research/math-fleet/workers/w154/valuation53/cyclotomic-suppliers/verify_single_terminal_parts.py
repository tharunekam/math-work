"""Check arithmetic consequences of the single-terminal theorem with exact integers."""
from fractions import Fraction
from itertools import combinations
from math import prod

from verify_prime_power_roots import composite_witness, factor


def divisors(x):
    return [i for i in range(1, x + 1) if x % i == 0]


def binary_components(base, indices):
    result = {}
    for d in indices:
        smaller = prod(c for e, c in result.items() if d % e == 0)
        result[d], remainder = divmod(base**d + 1, smaller)
        assert remainder == 0
    return result


def check_normalized_factors():
    delta = Fraction(1, 960)
    assert Fraction(101, 128) < 4 * (1 - Fraction(4, 5) / (1 - delta))
    assert 4 * (1 - Fraction(4, 5) * (1 - delta)) < Fraction(13, 16)
    assert Fraction(44, 59) > Fraction(5, 8)
    assert Fraction(4, 3) * Fraction(12, 10) == Fraction(8, 5)
    assert Fraction(4, 3) * Fraction(6, 5) * Fraction(20, 18) == Fraction(16, 9)
    assert Fraction(32, 17) > Fraction(16, 9)
    odd = even = 0
    for x in (4, 16, 64, 256):
        for d in range(3, 512, 2):
            primes = factor(d)
            if any(e != 1 for e in primes.values()):
                continue
            c = binary_components(x, divisors(d))[d]
            phi = prod(p - 1 for p in primes)
            h = Fraction(c, x**phi)
            if len(primes) % 2:
                u = x * (1 - h)
                assert 1 - Fraction(2, x) < u < 1
                if x == 4:
                    assert u > Fraction(5, 8)
                    if 3 not in primes:
                        assert Fraction(101, 128) < u < Fraction(13, 16)
                odd += 1
            else:
                assert 1 < h < 1 + Fraction(1, x)
                even += 1
    return odd, even


def check_binary():
    count = 0
    for mask in range(1 << 14):
        heights = [h for h in range(1, 15) if mask & (1 << (14-h))]
        if not (101 * 128 < mask < 13 * 1024):
            continue
        assert heights[:3] == [1, 2, 5] and heights[3] in (6, 7)
        vertices = [7]
        for a, b in zip(heights[:3], heights[1:4]):
            vertices.append(2**(b-a)*vertices[-1] - 1)
        assert vertices[1:] in ([13, 103, 205], [13, 103, 411])
        assert len(factor(vertices[-1])) > 1
        count += 1
    for length in range(3, 8193):
        rank, divisor = composite_witness(length)
        term = 1 + 2**rank * (2**length-1)
        assert 1 <= rank < length and 1 < divisor < term and term % divisor == 0
    return count


def free_part(c, factors):
    odd_roots = factor(c)
    if any(e != 1 or factors.get(p) != 1 for p, e in odd_roots.items()):
        return None
    pending = list(odd_roots)
    seen = set()
    terminals = set()
    while pending:
        p = pending.pop()
        assert p not in seen
        seen.add(p)
        children = factor(p+1)
        del children[2]
        if any(e != 1 or factors.get(v) != 1 for v, e in children.items()):
            return None
        pending.extend(children)
        if not children:
            terminals.add(p)
    return seen, terminals


def check_examples():
    known = (6, 60, 90, 87360, 146361946186458562560000)
    listed = {(0, 1): {3}, (1, 1): {3, 5}, (1, 3): {7, 13}}
    realized = {}
    for n in known:
        factors = factor(n)
        assert prod(1 + p**e for p, e in factors.items()) == 2*n
        a = factors[2]
        l = a & -a
        t, m = l.bit_length()-1, a//l
        components = binary_components(2**l, divisors(m))
        assert prod(components.values()) == 2**a + 1
        free = [((t, d), item) for d, c in components.items()
                if (item := free_part(c, factors)) is not None]
        assert not any(s1 & s2 for ((_, (s1, _)), (_, (s2, _))) in combinations(free, 2))
        single = 0
        for key, (vertices, leaves) in free:
            assert leaves
            if len(leaves) == 1:
                single += 1
                assert listed[key] == vertices
                realized.setdefault(key, []).append(n)
        repeated = sum(e for p, e in factors.items() if p > 2 and e > 1)
        mersenne = sum(1 for p, e in factors.items() if p > 2 and e == 1 and p & (p+1) == 0)
        assert mersenne >= 2*(len(components) - repeated)-single
        if n == 87360:
            assert mersenne == 2*(len(components) - repeated)-single == 2
    assert realized.keys() == listed.keys()
    return realized


if __name__ == '__main__':
    print('Odd/even support exact normalization checks:', check_normalized_factors())
    print('Endpoint interval binary masks of depth 14:', check_binary())
    print('8190 proper factor certificates all occur strictly before rank L.')
    print('Realized singleton components (t,d) in the five known examples:', check_examples())
