"""Exact finite arithmetic for exchanges at one 4-against-4 identity."""

from collections import Counter
from itertools import combinations, combinations_with_replacement


RELATION = (1, 1, 1, 1, -1, -1, -1, -1)
BASIS = [tuple(int(i == j) for i in range(8)) for j in range(8)]
SITES = [(a, b, c) for side in (0, 4)
         for a, b in combinations(range(side, side + 4), 2)
         for c in range(4 - side, 8 - side)]


def site_vector(site):
    a, b, c = site
    return tuple(x + y - z for x, y, z in zip(BASIS[a], BASIS[b], BASIS[c]))


def encode(vector):
    # Eliminate the final coordinate using RELATION. Every resulting
    # coordinate is at most two in absolute value on a single candidate.
    canonical = [v + vector[-1] * r for v, r in zip(vector, RELATION)]
    assert canonical[-1] == 0 and max(map(abs, canonical)) <= 2
    # The difference of two triple sums has digits between -12 and 12.
    # Reduction modulo 32 from the lowest digit makes this encoding exact.
    return sum(v * 32**i for i, v in enumerate(canonical[:-1]))


OLD = [encode(v) for v in BASIS]
NEW = {s: encode(site_vector(s)) for s in SITES}
assert len(set(OLD) | set(NEW.values())) == 56


def is_b3(labels):
    sums = [sum(t) for t in combinations_with_replacement(labels, 3)]
    return len(sums) == len(set(sums))


def quotient_distance(u, v):
    diff = [(x - y) * r for x, y, r in zip(u, v, RELATION)]
    median = sorted(diff)[3]
    return sum(abs(x - median) for x in diff) // 2


DIST = {(s, t): quotient_distance(site_vector(s), site_vector(t))
        for s in SITES for t in SITES}


def small_exchange_counts(deleted):
    old = [n for i, n in enumerate(OLD) if i not in deleted]
    singles = [s for s in SITES if is_b3(old + [NEW[s]])]
    pairs = [p for p in combinations(singles, 2) if is_b3(old + [NEW[s] for s in p])]
    degrees = Counter(s for p in pairs for s in p)
    if len(deleted) == 2:
        assert max(degrees.values()) == 1
        return len(singles), len(pairs), 0
    edges = set(pairs)
    triples = set()
    for triple in combinations(singles, 3):
        if all(p in edges for p in combinations(triple, 2)) and is_b3(
                old + [NEW[s] for s in triple]):
            triples.add(triple)
    for it in combinations(singles, 4):
        if all(t in triples for t in combinations(it, 3)):
            assert not is_b3(old + [NEW[s] for s in it])
    return len(singles), len(pairs), len(triples), 0


def find_template(middle, max_distance):
    def extend(labels, available, n):
        if not n:
            return ()
        for index, site in enumerate(available):
            if len(available) - index < n:
                break
            enlarged = labels + [NEW[site]]
            if is_b3(enlarged):
                others = [s for s in available[index + 1:]
                          if DIST[site, s] <= max_distance]
                rest = extend(enlarged, others, n - 1)
                if rest is not None:
                    return (site,) + rest
        return None

    for deleted in combinations(range(8), 4):
        base = [n for i, n in enumerate(OLD) if i not in deleted]
        admissible = [s for s in middle if is_b3(base + [NEW[s]])]
        insertion = extend(base, admissible, 5)
        if insertion is not None:
            return deleted, insertion
    return None


def main():
    assert small_exchange_counts((0, 1)) == (28, 14, 0)
    assert small_exchange_counts((0, 4)) == (24, 9, 0)
    assert small_exchange_counts((0, 1, 4)) == (38, 476, 949, 0)
    assert small_exchange_counts((0, 1, 2)) == (42, 588, 1226, 0)
    count = 0
    for left in combinations(range(8), 4):
        if left[0] != 0:
            continue
        right = tuple(i for i in range(8) if i not in left)
        word = ''.join('L' if i in left else 'R' for i in range(8))
        prefixes = [2 * word[:i].count('L') - i for i in range(1, 8)]
        if not (min(prefixes) < 0 < max(prefixes)):
            continue
        pos = left + right
        middle = [s for s in SITES if pos[s[0]] < pos[s[2]] < pos[s[1]]]
        template = find_template(middle, 2)
        assert template is not None
        deleted, insertion = template
        bound = max(DIST[s, t] for s, t in combinations(insertion, 2))
        assert bound <= 2
        print(word, ''.join(map(str, deleted)),
              ' '.join(''.join(map(str, s)) for s in insertion), bound)
        count += 1
    assert count == 21


if __name__ == '__main__':
    main()
