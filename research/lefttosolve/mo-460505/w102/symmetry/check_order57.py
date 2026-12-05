"""Exclude a nonabelian group of order 57 on the putative (133,3,13) geometry."""
from collections import Counter
from itertools import combinations, product

P = 19


def translate(point, increment):
    layer, index = divmod(point, P)
    return layer*P + (index + increment) % P


def rotate(point):
    layer, index = divmod(point, P)
    if layer:
        # Two regular orbits with three translation layers each.
        layer = 1 + ((layer - 1)//3)*3 + layer % 3
    return layer*P + 7*index % P


def orbit(line):
    triples = set()
    for _ in range(3):
        for d in range(P):
            triples.add(tuple(sorted(translate(x, d) for x in line)))
        line = tuple(rotate(x) for x in line)
    return triples


def line_lookup(lines):
    return {pair: line for line in lines for pair in combinations(line, 2)}


def cycles_at_zero():
    return sorted({tuple(sorted((i, rotate(i), rotate(rotate(i)))))
                   for i in range(1, P)})


def translation_normal_form(triple):
    return min(tuple(sorted((x-y) % P for x in triple)) for y in triple)


def orbit_is_a_cap(cycles):
    counter = Counter()
    triples = {translation_normal_form(t) for t in combinations(range(P), 3)}
    for t in sorted(triples):
        lines = orbit(t)
        if len(line_lookup(lines)) != 3*len(lines):
            counter["repeated pair"] += 1
            continue
        # A nontrivial h-stable plane through zero can contain one or two cycles.
        admissible = []
        for n in (1, 2):
            for indices in combinations(range(6), n):
                intersection = {0}.union(*(cycles[i] for i in indices))
                if all(len(intersection.intersection(l)) != 2 for l in lines):
                    admissible.append(sum(1 << i for i in indices))
        attainable = {0}
        for block in admissible:
            attainable |= {s | block for s in attainable if not s & block}
        assert 63 not in attainable
        counter["no cycle partition"] += 1
    assert counter == {"repeated pair": 27, "no cycle partition": 24}
    print(f"Internal orbit check: {dict(counter)}")


def mixed_orbits():
    uncovered = set(combinations(range(P), 2))
    representatives = []
    while uncovered:
        representative = min(uncovered)
        representatives.append(representative)
        uncovered -= {t[:2] for t in orbit((*representative, P))}
    assert representatives == [(0, 1), (0, 2), (0, 4)]
    return [{z: orbit((*pair, z)) for z in range(P, 7*P)} for pair in representatives]


def normalized_assignments():
    # All three pair orbits use the same regular orbit, or one uses the other.
    for y, z in product(range(P, 4*P), repeat=2):
        yield P, y, z
    for singleton in range(3):
        for y in range(P, 4*P):
            assignment = [P, y]
            assignment.insert(singleton, 4*P)
            yield tuple(assignment)


def test_assignment(cycles, mixed, assignment):
    lines = set.union(*(family[z] for family, z in zip(mixed, assignment)))
    lookup = line_lookup(lines)
    if len(lookup) != 3*len(lines):
        return "repeated pair", None
    small_obstruction = None
    for cycle in cycles:
        root_points = {0, *cycle}
        known = root_points
        while True:
            after = known.union(*(lookup.get(q, ()) for q in combinations(sorted(known), 2)))
            if len(after) > 13 or (after & set(range(P))) != root_points:
                return "wrong plane size or orbit intersection", None
            if after == known:
                break
            known = after
        if len(known) == 7:
            line_count = sum(known.issuperset(line) for line in lines)
            if line_count > 5:
                small_obstruction = (cycle, tuple(sorted(known)), line_count)
    assert small_obstruction, assignment
    return "six lines on seven points", small_obstruction


def main():
    cycles = cycles_at_zero()
    assert len(cycles) == 6
    orbit_is_a_cap(cycles)
    mixed = mixed_orbits()
    counts = Counter()
    for assignment in normalized_assignments():
        reason, witness = test_assignment(cycles, mixed, assignment)
        counts[reason] += 1
        if witness:
            print(f"assignment={assignment}, cycle={witness[0]}, "
                  f"seven points={witness[1]}, internal lines={witness[2]}")
    assert counts == {"repeated pair": 1734, "wrong plane size or orbit intersection": 1680,
                      "six lines on seven points": 6}
    print(f"External assignment check: {dict(counts)}")


if __name__ == "__main__":
    main()
