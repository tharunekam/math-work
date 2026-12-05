"""Replay the random-cut identities for fast gap counts and reciprocal weights."""
from collections import Counter
from itertools import combinations


def positive_pairs(marks):
    return {(y-x, y) for x, y in combinations(sorted(marks), 2)}


def checked_sidon(marks):
    pairs = positive_pairs(marks)
    assert len({d for d, _ in pairs}) == len(pairs)
    return pairs


def join(prefix, regular):
    old_differences = {d for d, _ in checked_sidon(prefix)}
    removed = {y for d, y in checked_sidon(regular) if d in old_differences}
    assert len(removed) <= len(old_differences)
    checked_sidon(prefix | (regular - removed))


def replay(p):
    M = p * (p-1)
    g = next(a for a in range(2, p) if len({pow(a,i,p) for i in range(p-1)}) == p-1)
    ruler = [x for x in range(M) if x % p == pow(g, x, p)]
    assert len(ruler) == p-1
    prefix = {0, 1, 3}
    u = M + 2*max(prefix) + 1
    period = 48
    good = lambda x: 19 <= x % period <= 29
    outcomes = Counter()
    far_counts = Counter()
    masked_counts = Counter()
    ratios = ((5, 4), (3, 2), (2, 1), (3, 1), (9, 1))
    N = 2*M//3
    for shift in range(M):
        points = {(x+shift) % M for x in ruler}
        pairs = checked_sidon(points)
        outcomes.update(pairs)
        kept = {x for x in points if good(x)}
        join(prefix, kept)
        join(prefix, {u+x for x in points})
        for numerator, denominator in ratios:
            far_counts[numerator, denominator] += sum(
                d <= N and denominator*(u+y) <= numerator*d for d,y in pairs)
            masked_counts[numerator, denominator] += sum(
                d <= N and good(y) and good(y-d) and denominator*y <= numerator*d
                for d,y in pairs)
    possible = {(d,y) for d in range(1,M) if d%p and d%(p-1) for y in range(d,M)}
    assert set(outcomes)==possible and set(outcomes.values())=={1}
    for ratio in ratios:
        a,b = ratio
        assert far_counts[ratio] == sum(d<=N and b*(u+y)<=a*d for d,y in possible)
        assert masked_counts[ratio] == sum(
            d<=N and good(y) and good(y-d) and b*y<=a*d for d,y in possible)
    # Comparing the whole y-histogram verifies every weighted average of 1/(u+y).
    assert Counter(y for d,y in outcomes if d*d>=M) == Counter(
        y for d in range(1,M) if d*d>=M and d%p and d%(p-1) for y in range(d,M))
    return M, len(possible)


if __name__ == "__main__":
    result=[replay(p) for p in (3,5,7,11,13,17,19)]
    print("7 primes,",sum(m for m,_ in result),"cyclic cuts,",
          sum(n for _,n in result),"distinct gap/endpoint pairs")
