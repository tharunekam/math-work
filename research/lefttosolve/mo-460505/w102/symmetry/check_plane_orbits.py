"""Exclude extremal intersections of prime point orbits with a 13-point plane."""
from itertools import combinations


def shift(subset, delta, p):
    return frozenset((point + delta) % p for point in subset)


def normalize(subset, p):
    return min(tuple(sorted(shift(subset, -a, p))) for a in subset)


def differences(subset, p):
    return {min((x-y) % p, (y-x) % p) for x, y in combinations(subset, 2)}


def orbit_shapes(p, size, internal_base):
    internal = {shift(internal_base, d, p) for d in range(p)} if internal_base else set()
    shapes = set()
    for tail in combinations(range(1, p), size - 1):
        points = frozenset([0, *tail])
        if any(len(points & line) == 2 for line in internal):
            continue
        if any(len(overlap := points & shift(points, d, p)) > 2 and overlap not in internal
               for d in range(1, (p+1)//2)):
            continue
        if p == 11:
            # There are no lines inside this orbit, so every common multiplier is valid.
            shape = min(normalize([a*x % p for x in points], p) for a in range(1, p))
        else:
            shape = normalize(points, p)
        shapes.add(shape)
    return [(frozenset(shape), internal) for shape in sorted(shapes)]


def point_incidence_patterns(p, cap):
    """For each outside point choose the set of plane indices containing it."""
    require = {d for d in range(1, (p+1)//2) if len(cap & shift(cap, d, p)) == 2}
    assert all(len(cap & shift(cap, d, p)) in (2, 3) for d in range(1, p))
    remaining = 13 - len(cap)
    possible = {}
    for degree in range(1, remaining + 1):
        if degree*(degree-1)//2 > len(require):
            break
        pool = {normalize(t, p) for t in combinations(range(p), degree)}
        good = []
        for t in sorted(pool):
            diffs = differences(t, p)
            if len(diffs) != degree*(degree-1)//2 or not diffs <= require:
                continue
            # Three planes through the same outside point cannot also share an orbit point.
            # Otherwise their entire common line would contain two orbit points and occur
            # in three translates, contradicting both the two-fold difference multiplicity
            # for such a pair and closure of the known internal lines (see proof).
            if any(shift(cap, a, p) & shift(cap, b, p) & shift(cap, c, p)
                   for a, b, c in combinations(t, 3)):
                continue
            good.append((t, diffs))
        possible[degree] = good

    def choose(total, uncovered, minimum, current):
        if total == 0:
            if not uncovered:
                yield tuple(current)
            return
        for degree, values in possible.items():
            if degree > total:
                continue
            for item, diffs in values:
                key = (degree, item)
                if key < minimum or not diffs <= uncovered:
                    continue
                yield from choose(total - degree, uncovered - diffs, key, current + [item])

    yield from choose(remaining, require, (1, ()), [])


def specified_lines(p, cap, internal, pattern):
    points = set(cap)
    lines = {line for line in internal if line <= cap}
    for label, indices in enumerate(pattern, 1):
        for delta in range(p):
            planes = shift(indices, delta, p)
            if 0 not in planes:
                continue
            point = p*label + delta
            points.add(point)
            for j in planes - {0}:
                pair = cap & shift(cap, j, p)
                assert len(pair) == 2
                lines.add(pair | {point})
    assert len(points) == 13
    return points, lines


def completions(points, forced):
    pairs = set(combinations(sorted(points), 2))
    for block in forced:
        for pair in combinations(sorted(block), 2):
            pairs.remove(pair)
    candidates = {triple: set(combinations(triple, 2)) for triple in combinations(sorted(points), 3)}
    candidates = {t: ps for t, ps in candidates.items() if ps <= pairs}
    support = {pair: {t for t, ps in candidates.items() if pair in ps} for pair in pairs}

    def visit(uncovered, available, chosen):
        if not uncovered:
            yield {frozenset(t) for t in chosen} | forced
            return
        branch = min((support[pair] & available for pair in uncovered), key=len)
        for t in sorted(branch):
            used = candidates[t]
            conflicts = set.union(*(support[pair] for pair in used))
            yield from visit(uncovered - used, available - conflicts, chosen + [t])

    yield from visit(pairs, set(candidates), [])


def witness(p, system):
    def move(x, delta):
        return p*(x//p) + (x+delta) % p
    lines = {tuple(sorted(move(x, delta) for x in t)) for t in system for delta in range(p)}
    through = {pair: t for t in lines for pair in combinations(t, 2)}
    assert len(through) == 3*len(lines)
    points = sorted({x for t in lines for x in t})
    for seed in combinations(points, 3):
        if seed[0] % p:
            continue
        known = set(seed)
        while len(known) <= 13:
            expanded = known.union(*(through.get(pair, ()) for pair in combinations(sorted(known), 2)))
            if expanded == known:
                break
            known = expanded
        if len(known) > 13:
            return seed
    raise AssertionError("An unexcluded system remains")


def audit(p, size, bases):
    systems = 0
    for base in bases:
        shapes = orbit_shapes(p, size, base)
        print(f"p={p}, internal={base}, extremal shapes={len(shapes)}")
        for cap, internal in shapes:
            for x, y in combinations(cap, 2):
                if not any({x, y} <= line for line in internal):
                    assert len(cap & shift(cap, x-y, p)) == 2
            patterns = list(point_incidence_patterns(p, cap))
            print(f"  orbit intersection {sorted(cap)}, {len(patterns)} outside patterns")
            for pattern in patterns:
                points, forced = specified_lines(p, cap, internal, pattern)
                seeds = [witness(p, design) for design in completions(points, forced)]
                systems += len(seeds)
                print(f"  {pattern}, {len(seeds)} completions, {len(seeds)} forbidden hulls")
    return systems


if __name__ == "__main__":
    assert audit(11, 5, [()]) == 120
    assert audit(19, 7, [(), (0, 1, 4), (0, 1, 8)]) == 4
