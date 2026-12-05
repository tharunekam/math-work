"""Exact four-column trace check for singleton matched and ≤2 unmatched incidences."""
from itertools import permutations, product

POINTS = tuple(product((-1, 0, 1), repeat=3))
INDEX = {p: i for i, p in enumerate(POINTS)}
CENTER = (0, 0, 0)


def minimal_traces():
    traces = set()
    for start in POINTS:
        if start == CENTER:
            continue
        for active in product((False, True), repeat=3):
            if any(value and not moves for value, moves in zip(start, active)):
                continue

            def visit(point, counts, seen):
                if all(counts[i] == 2 * active[i] for i in range(3)):
                    assert point == tuple(-a for a in start)
                    traces.add(frozenset(seen))
                    return
                for j in range(3):
                    if counts[j] == 2 * active[j]:
                        continue
                    if start[j]:
                        directions = (-start[j],)
                    elif counts[j] == 0:
                        directions = (-1, 1)
                    else:
                        directions = (-point[j],)
                    for delta in directions:
                        new = list(point)
                        new[j] += delta
                        q = tuple(new)
                        if q == CENTER:
                            continue
                        order = list(counts)
                        order[j] += 1
                        visit(q, order, seen | {INDEX[q]})

            visit(start, (0, 0, 0), {INDEX[start]})
    minimal = []
    for s in sorted(traces, key=lambda s: (len(s), sorted(s))):
        if not any(t <= s for t in minimal):
            minimal.append(s)
    return tuple(tuple(sorted(s)) for s in minimal)


def representative(s):
    candidates = []
    for perm in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            image = (tuple(signs[k] * POINTS[i][perm[k]] for k in range(3)) for i in s)
            candidates.append(tuple(sorted(INDEX[v] for v in image)))
    return min(candidates)


def det3(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1])
            - a[1] * (b[0]*c[2] - b[2]*c[0])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def physical_columns(j):
    out = []
    for point in POINTS:
        c = [2*x for x in point]
        c.insert(j, 1)
        out.append(tuple(c))
    return out


def last_masks():
    # For fixed first three columns, the mask records all fourth vectors of determinant +1.
    cols = [physical_columns(j) for j in range(4)]
    masks = []
    for a in cols[0]:
        layer = []
        for b in cols[1]:
            line = []
            for c in cols[2]:
                coef = []
                for i in range(4):
                    minors = [x[:i] + x[i+1:] for x in (a, b, c)]
                    coef.append((-1)**(3+i) * det3(*minors))
                mask = 0
                for j, w in enumerate(cols[3]):
                    if sum(x*y for x, y in zip(coef, w)) == 1:
                        mask |= 1 << j
                line.append(mask)
            layer.append(line)
        masks.append(layer)
    return masks


def main():
    traces = minimal_traces()
    reps = sorted({representative(s) for s in traces})
    widths = {k: sum(len(s) == k for s in traces) for k in (5, 7)}
    assert widths == {5: 24, 7: 624} and len(traces) == 648 and len(reps) == 20
    full = last_masks()
    coded = [sum(1 << i for i in s) for s in traces]
    checked_masks = set()
    checks = 0
    for first in reps:
        by_second = [[0]*27 for _ in range(27)]
        for i in first:
            for j in range(27):
                for k in range(27):
                    by_second[j][k] |= full[i][j][k]
        for second in traces:
            by_third = [0]*27
            for j in second:
                for k in range(27):
                    by_third[k] |= by_second[j][k]
            for third in traces:
                allowed = 0
                for k in third:
                    allowed |= by_third[k]
                if allowed not in checked_masks:
                    assert all(allowed & s for s in coded), (first, second, third)
                    checked_masks.add(allowed)
                checks += 1
    print("traces", len(traces), "size_counts", widths, "first_orbits", len(reps))
    print("first_three_profiles", checks, "valid_last_masks", len(checked_masks))
    assert checks == 8398080


if __name__ == "__main__":
    main()
