"""Finite replay for the pentagon construction on projective-plane layers."""

from hashlib import sha256
from itertools import combinations
from pathlib import Path


def projective_plane(q):
    # The first nonzero homogeneous coordinate is normalized to 1 in F_q.
    coords = [(1, x, y) for x in range(q) for y in range(q)]
    coords.extend((0, 1, y) for y in range(q))
    coords.append((0, 0, 1))
    rows = [
        {j for j, line in enumerate(coords) if sum(x * y for x, y in zip(p, line)) % q == 0}
        for p in coords
    ]
    assert len(rows) == q * q + q + 1
    assert all(len(row) == q + 1 for row in rows)
    assert all(sum(j in row for row in rows) == q + 1 for j in range(len(rows)))
    assert all(len(a & b) == 1 for a, b in combinations(rows, 2))
    return rows


def check_matching(rows, omitted_point, omitted_line):
    """Exhibit and verify a perfect matching after one deletion from each part."""
    partner = {}

    def augment(p, visited):
        for line in sorted(rows[p]):
            if line == omitted_line or line in visited:
                continue
            visited.add(line)
            if line not in partner or augment(partner[line], visited):
                partner[line] = p
                return True
        return False

    remaining = set(range(len(rows)))
    for p in sorted(remaining - {omitted_point}):
        assert augment(p, set())
    assert set(partner) == remaining - {omitted_line}
    assert set(partner.values()) == remaining - {omitted_point}
    assert all(line in rows[p] for line, p in partner.items())


def check_equality_cases(rows):
    """For fixed chosen points, the largest allowed line set is their non-neighbors."""
    m = len(rows)
    row_bits = [sum(1 << line for line in row) for row in rows]
    neighborhoods = [0] * (1 << m)
    equality = []
    for points in range(1 << m):
        if points:
            bit = points & -points
            neighborhoods[points] = neighborhoods[points ^ bit] | row_bits[bit.bit_length() - 1]
        size = points.bit_count() + m - neighborhoods[points].bit_count()
        assert size <= m
        if size == m:
            equality.append(points)
    assert equality == [0, (1 << m) - 1]
    return len(neighborhoods)


def build_layers(rows, omitted=None):
    m = len(rows)
    points = [p for p in range(m) if p != omitted]
    layer_size = len(points) + m
    graph = [set() for _ in range(5 * layer_size)]
    point_layers = []
    line_layers = []

    def edge(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for layer in range(5):
        offset = layer * layer_size
        point_layers.append(set(range(offset, offset + len(points))))
        line_layers.append(set(range(offset + len(points), offset + layer_size)))
        for i, p in enumerate(points):
            for line in rows[p]:
                edge(offset + i, offset + len(points) + line)
            edge(offset + i, ((layer + 1) % 5) * layer_size + i)
    vertical = {frozenset(k * layer_size + i for k in range(5)) for i in range(len(points))}
    return graph, point_layers, line_layers, vertical


def check_short_cycles(graph, expected):
    # Start at the least vertex. Keep just one of the two orientations.
    counts = [0] * 6
    found = set()

    def walk(start, path):
        length, end = len(path), path[-1]
        if length >= 3 and start in graph[end] and path[1] < end:
            counts[length] += 1
            if length == 5:
                found.add(frozenset(path))
        if length < 5:
            for v in graph[end]:
                if v > start and v not in path:
                    walk(start, path + (v,))

    for start in range(len(graph)):
        walk(start, (start,))
    assert counts[3:] == [0, 0, len(expected)] and found == expected
    return counts[3:]


def check_layer_choices(rows):
    graph, point_layers, line_layers, _ = build_layers(rows)
    # All matchings with arbitrary deleted point and line imply strict Hall on
    # every nonempty proper point subset. Thus these 32 choices include every
    # set of size 5m: each layer must select precisely one entire part.
    maxima = []
    for mask in range(32):
        chosen = set().union(
            *(point_layers[i] if mask & (1 << i) else line_layers[i] for i in range(5))
        )
        assert len(chosen) == 5 * len(rows)
        independent = all(graph[v].isdisjoint(chosen) for v in chosen)
        adjacent = any(mask & (1 << i) and mask & (1 << ((i + 1) % 5)) for i in range(5))
        assert independent == (not adjacent)
        if independent:
            maxima.append(chosen)
    assert len(maxima) == 11

    for hit in range(32):
        # One representative point per hit layer suffices. A full-point choice
        # is lost as soon as any point of that layer is removed.
        removed = {min(point_layers[i]) for i in range(5) if hit & (1 << i)}
        survivors = sum(chosen.isdisjoint(removed) for chosen in maxima)
        expected = sum(
            mask & hit == 0 and all(
                not (mask & (1 << i) and mask & (1 << ((i + 1) % 5))) for i in range(5)
            )
            for mask in range(32)
        )
        assert survivors == expected and (survivors == 1) == (hit == 31)
    return len(maxima)


def check_order(q):
    rows = projective_plane(q)
    m = len(rows)
    # For fixed omitted p, each nonempty S avoiding p has a neighbor l. The
    # (p,l)-matching embeds S into N(S) minus l, proving strict Hall for S.
    for p in range(m):
        for line in range(m):
            check_matching(rows, p, line)
    subsets = check_equality_cases(rows) if q <= 3 else None
    intact_count = check_layer_choices(rows)
    graph, _, lines, vertical = build_layers(rows, omitted=0)
    size = len(graph)
    edges = sum(map(len, graph)) // 2
    degree = min(map(len, graph))
    assert (size, edges, degree) == (5 * (2 * m - 1), 5 * (m - 1) * (q + 2), q)
    seen = {0}
    stack = [0]
    while stack:
        new = graph[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    assert len(seen) == size
    cycles = check_short_cycles(graph, vertical)
    all_lines = set.union(*lines)
    assert len(all_lines) == 5 * m and all(graph[v].isdisjoint(all_lines) for v in all_lines)
    print(f"q={q} vertices={size} edges={edges} min_degree={degree} connected=yes "
          f"cycles_3_4_5={','.join(map(str, cycles))} alpha={len(all_lines)}")
    print(f"    perfect_matchings_checked={m*m} point_subsets_enumerated={subsets or 'omitted'} "
          f"intact_maxima={intact_count} hit_patterns_checked=32 punctured_maxima=1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so all assertions are checked.")
    print("Run: python3 -I verify_plane.py")
    print("source_sha256=" + sha256(Path(__file__).read_bytes()).hexdigest())
    for order in (2, 3, 5):
        check_order(order)
    print("PASS")
