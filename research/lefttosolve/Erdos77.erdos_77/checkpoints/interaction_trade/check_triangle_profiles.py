"""Exhaust every labeled triangle-avoiding replacement on at most five vertices."""

from collections import Counter
from itertools import combinations, permutations, product
import json


def clauses_for(fixed, bits, cross, triples):
    families = [set(), set()]
    for triple in triples:
        known = {(bits >> fixed[e]) & 1 for e in triple if e in fixed}
        free = sum(1 << cross[e] for e in triple if e in cross)
        if len(known) == 1:
            if free == 0:
                return None
            families[known.pop()].add(free)
    return tuple(map(frozenset, families))


def minimal_clauses(families):
    return tuple(frozenset(e for e in c if not any(d != e and e & d == d for d in c))
                 for c in families)


def peel(families):
    live = minimal_clauses(families)
    while True:
        support = [0, 0]
        for c, family in enumerate(live):
            for edge in family:
                support[c] |= edge
        common = support[0] & support[1]
        nxt = tuple(frozenset(e for e in c if e & common == e) for c in live)
        if nxt == live:
            return live
        live = nxt


def candidates(families, pairs):
    choices = []
    for color in (0, 1):
        hits = [h for h in range(1 << pairs) if all(h & e for e in families[color])]
        minimal = [h for h in hits if not any(q != h and q & h == q for q in hits)]
        good = {h for h in minimal if all(h & e != e for e in families[1 - color])}
        choices.append((good, set(minimal) - good))
    return choices


def positive_witness(choices, pairs):
    profiles = {(1,) * pairs}
    for good, _ in choices:
        for h in good:
            profiles.add(tuple(1 if h >> i & 1 else 1 + h.bit_count() for i in range(pairs)))
    if pairs == 3:
        profiles.update(permutations((1, 2, 3)))
    for w in sorted(profiles):
        def price(h):
            return sum(weight for i, weight in enumerate(w) if h >> i & 1)
        if all(not bad or min(map(price, good)) < min(map(price, bad)) for good, bad in choices):
            return w
    return None


def is_path_obstruction(families):
    for a, b, c, d in permutations((1,2,4,8)):
        if families == (frozenset((a|b, a|c, b|d)), frozenset((a|d, b|c, c|d))):
            return True
    return False


def is_avoider(triples, fixed, bits, cross, paint):
    for tri in triples:
        colors = {(bits >> fixed[e]) & 1 if e in fixed else (paint >> cross[e]) & 1 for e in tri}
        if len(colors) == 1:
            return False
    return True


def run():
    summary = Counter()
    by_shape = {}
    for size in range(6):
        vertices = range(size)
        elist = list(combinations(vertices, 2))
        triples = [list(combinations(t, 2)) for t in combinations(vertices, 3)]
        for old in range(size+1):
            for new in range(size-old+1):
                kept = size-old-new
                cross = {e:i for i,e in enumerate(product(range(old), range(old,old+new)))}
                fixed = {e:i for i,e in enumerate(e for e in elist if e not in cross)}
                counts = Counter()
                for bits in range(1 << len(fixed)):
                    raw = clauses_for(fixed, bits, cross, triples)
                    if raw is None:
                        continue
                    solutions = []
                    for paint in range(1 << len(cross)):
                        red = all(paint & e for e in raw[0])
                        blue = all(paint & e != e for e in raw[1])
                        assert (red and blue) == is_avoider(triples, fixed, bits, cross, paint)
                        summary["full_paint_equivalences"] += 1
                        if red and blue:
                            solutions.append(paint)
                    if not solutions:
                        continue
                    counts["satisfiable_fixed_colorings"] += 1
                    for stage, families in (("raw",raw), ("minimal",minimal_clauses(raw)), ("core",peel(raw))):
                        choices = candidates(families,len(cross))
                        assert all(good for good, _ in choices)
                        prices = positive_witness(choices,len(cross))
                        exceptional = sorted((old,new)) == [1,4]
                        if exceptional:
                            assert is_path_obstruction(families)
                            assert prices is None
                        else:
                            assert prices is not None, (old,new,kept,bits,stage,families)
                        counts[stage + ("_path_obstructions" if exceptional else "_common_profiles")] += 1
                if counts:
                    by_shape[f"{old}x{new}+{kept}"] = dict(counts)
                    summary.update(counts)
    return {"counts": dict(summary), "by_shape": by_shape}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
