"""Exact finite checks of translated pair windows and mixed convolution bounds."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random


def subsets(items):
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def is_b3(items):
    triples = list(combinations_with_replacement(items, 3))
    return len({sum(t) for t in triples}) == len(triples)


def block_max(items, width):
    return max((sum(a <= b <= a + width for b in items) for a in items), default=0)


def convolution_square(f, g):
    values = Counter()
    for x, wx in f.items():
        for y, wy in g.items():
            values[x + y] += wx * wy
    return sum(z * z for z in values.values())


def square_norm(f):
    return sum(value * value for value in f.values())


def test():
    rng = Random(410033)
    cases = sum_cases = difference_cases = weighted_cases = 0
    b3sets = [a for a in subsets(tuple(range(12))) if a and is_b3(a)]
    b3sets.append((0, 1, 4, 16, 64, 256))
    for a in b3sets:
        n = len(a)
        sums = sorted({x + y for x in a for y in a})
        diffs = sorted({x - y for x in a for y in a})
        maxima = {h: (block_max(a, h), block_max(sums, h), block_max(diffs, h))
                  for h in range(16)}
        for r in maxima:
            m = maxima[r][0]
            for h in maxima:
                room = h + r + 1
                assert m * maxima[h][1] <= 3 * room
                assert (m - 1) * (maxima[h][2] - 1) <= 2 * room
                cases += 1
        for x in subsets(a):
            if not x:
                continue
            f = dict.fromkeys(x, 1)
            for ys, signed in ((sums, False), (diffs, True)):
                # Exhaust every pair-value subset for these small ground sets.
                if len(ys) <= 8:
                    choices = subsets(ys)
                else:
                    choices = [ys, *([y for y in ys if rng.randrange(2)] for _ in range(25))]
                for y in choices:
                    g = dict.fromkeys(y, 1)
                    assert convolution_square(f, g) <= 3 * len(x) * len(y)
                    if signed:
                        difference_cases += 1
                    else:
                        sum_cases += 1
        for _ in range(30):
            f = {x: rng.randint(-7, 7) for x in a}
            g = {y: rng.randint(-7, 7) for y in sums}
            assert convolution_square(f, g) <= 3 * square_norm(f) * square_norm(g)
            g = {y: rng.randint(-7, 7) for y in diffs}
            e = convolution_square(f, g)
            q = square_norm(f) * square_norm(g)
            assert e <= 2*q or (e - 2*q)**2 <= 2*q*q
            g[0] = 0
            assert convolution_square(f, g) <= 3 * square_norm(f) * square_norm(g)
            weighted_cases += 3
        f = dict.fromkeys(a, 1)
        for w0, w in ((0, 1), (1, 1), (2, 3), (-3, 2)):
            g = {d: w if d else w0 for d in diffs}
            formula = n * (w0 + (n-1)*w)**2 + n*(n-1)*(2*n-3)*w*w
            assert convolution_square(f, g) == formula
        g = dict.fromkeys(sums, 1)
        expected = 9*(n*(n-1)*(n-2)//6) + 4*n*(n-1) + n
        assert convolution_square(f, g) == expected
    print(f'{len(b3sets)} B3 sets, {cases} translated window parameter pairs, '
          f'{sum_cases} sum and {difference_cases} difference indicator energies, '
          f'{weighted_cases} signed-weight inequalities; all exact checks passed')


if __name__ == '__main__':
    test()
