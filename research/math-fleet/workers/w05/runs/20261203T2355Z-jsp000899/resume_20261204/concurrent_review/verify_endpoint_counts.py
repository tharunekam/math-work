"""Independent combinatorial checks for the C13 star and leaf footprints."""

from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path


def ternary_necklaces(length):
    """Generate least cyclic representatives by extending periodic prefixes."""
    letters = [0] * (length + 1)

    def extend(position, period):
        if position > length:
            if length % period == 0:
                yield tuple(letters[1:])
            return
        letters[position] = letters[position - period]
        yield from extend(position + 1, period)
        for digit in range(letters[position - period] + 1, 3):
            letters[position] = digit
            yield from extend(position + 1, position)

    yield from extend(1, 1)


def height(item, items, precedes, base):
    return max([base(item)] + [
        height(other, items, precedes, base) + 1
        for other in items if other != item and precedes(other, item)
    ])


@lru_cache(None)
def rank_constraints(triples, pairs):
    def triple_precedes(u, v):
        return u[0] <= v[0] and u[1] >= v[1] and u[2] <= v[2]

    def pair_precedes(u, v):
        return u[0] <= v[0] and u[1] <= v[1]

    return all(height(t, triples, triple_precedes, lambda u: 2 + u[2]) <= 4
               for t in triples) and all(
                   height(p, pairs, pair_precedes, lambda _: 1) <= 3
                   for p in pairs)


def check_star():
    surviving = set()
    total = 0
    for word in ternary_necklaces(13):
        if len(set(word)) != 3:
            continue
        rev = word[::-1]
        if min(rev[j:] + rev[:j] for j in range(13)) < word:
            continue
        total += 1
        cyclic = word + word[:2]
        triples = set()
        pairs = set()
        for a, b, c in zip(cyclic, cyclic[1:], cyclic[2:]):
            triples.add((min(a, c), b, max(a, c)))
            pairs.add(tuple(sorted((a, b))))
        if rank_constraints(frozenset(triples), frozenset(pairs)):
            surviving.add("".join(map(str, word)))
    source = Path(__file__).resolve().parent.parent / "matching_rigidity" / "c13_ternary_words.txt"
    assert total == 61278 and len(surviving) == 52
    assert surviving == set(source.read_text().splitlines())
    print("C13 ternary cycle words:", total, "examined,", len(surviving), "survived; file agrees")


def leaf_patterns(order):
    half = (order - 1) // 2
    accepted = marked = 0
    for multiset in combinations_with_replacement(range(order), 13 - order):
        counts = tuple(multiset.count(i) for i in range(order))
        if max(counts) > 2:
            continue
        canonical = min(w[i:] + w[:i]
                        for w in (counts, counts[::-1]) for i in range(order))
        if counts != canonical:
            continue
        points = []
        for i in range(order):
            points.append((i, 0))
            parent = (i - half) % order
            points.extend((parent, j) for j in range(1, counts[parent] + 1))
        edges = [(points.index((i, 0)), points.index(((i + half) % order, 0)))
                 for i in range(order)]
        edges.extend((points.index((p, 0)), points.index((p, j))) for p, j in points if j)
        adjacent = [set() for _ in points]
        for i, j in edges:
            adjacent[i].add(j)
            adjacent[j].add(i)
        if any(not neighbors.intersection({(i + 6) % 13, (i - 6) % 13})
               for i, neighbors in enumerate(adjacent)):
            continue
        accepted += 1
        protected = {i % 13 for a in range(13) if (a + 6) % 13 not in adjacent[a]
                     for i in range(a, a + 6)}
        marked += len(protected) == 13
    return accepted, marked


if __name__ == "__main__":
    check_star()
    for size, expected in ((5, (1, 1)), (7, (10, 6)), (9, (13, 0)), (11, (6, 0))):
        observed = leaf_patterns(size)
        assert observed == expected
        print("13 endpoints with cycle of order", size, "accepted, fully marked:", *observed)
