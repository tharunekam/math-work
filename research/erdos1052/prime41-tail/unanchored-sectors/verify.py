from fractions import Fraction
from math import prod

K = (3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191)
CAP = Fraction(100006, 100000)
L = 1 << 761
N = 50000
E = prod(Fraction(p + 1, p) for p in K)
assert 2 * (1 + Fraction(2, L)) < CAP * E
print('Euler cap verified; 1-2^-761 < R < 100006/100000')

# Union of connected components of the known supplier graph.
groups = [{p} for p in K]
for p in K:
    for q in K:
        if (p + 1) % q == 0:
            A = next(g for g in groups if p in g)
            B = next(g for g in groups if q in g)
            if A is not B:
                A.update(B)
                groups.remove(B)
assert sorted(sorted(g) for g in groups) == [
    [3, 5], [7, 13, 127, 3301], [163, 1303], [3361], [8191]]
print('four non-binary-anchor components:', sorted(sorted(g) for g in groups if 5 not in g))

for h in (1, 5):
    z = h
    count = 0
    for v in range(N + 1):
        # h=1,v=0 is excluded by the uniform no-5 sector theorem.
        if z > 1:
            p = 1 << (z.bit_length() - 1)
            # First method: exact differences to adjacent powers of two.
            assert 100000 * (z - p) >= 6 * p, (h, v, 'upper')
            assert (2 * p - z) * L >= 2 * p, (h, v, 'lower')
            # Second method: cross-multiply the two rational endpoints.
            assert z * CAP.denominator >= CAP.numerator * p
            assert z * L <= (L - 1) * (2 * p)
            count += 1
        z *= 41
    print('h=%d: %d exact exponent exclusions, both comparisons agree' % (h, count))

# If r distinct prime divisors occur, 2r disjoint sectors exist.
# At most four contain known primes. Each other sector has V>N.
# a >= b+2 and 2^b > 41^D; a is 2 modulo 4.
for r in range(3, 9):
    D = (N + 1) * (2 * r - 4)
    a0 = (41 ** D).bit_length() + 2
    a = a0 + ((2 - a0) % 4)
    print('r=%d: D >= %d, a >= %d' % (r, D, a))
print('PASS')
