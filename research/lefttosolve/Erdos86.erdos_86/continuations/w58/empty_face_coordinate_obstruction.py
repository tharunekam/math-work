"""Check the Q5 coordinate-exchange obstruction by enumerating all crossing sets."""

from itertools import combinations


N = 5
LOWER_ENDPOINTS = (
    (2, 6, 8, 10, 14, 18, 20, 22, 28, 30),
    (0, 1, 4, 5, 8, 13, 16, 20, 25, 28),
    (0, 8, 9, 11, 16, 17, 19, 24, 25, 26, 27),
    (1, 2, 4, 5, 6, 16, 18, 19, 21, 22),
    (1, 3, 4, 5, 7, 8, 9, 10, 11, 14),
)

EDGES = [(v, k) for v in range(2**N) for k in range(N) if not v & (1 << k)]
EDGE_BITS = {e: 1 << index for index, e in enumerate(EDGES)}
FACES = {
    (v, i, j): sum(EDGE_BITS[e] for e in (
        (v, i), (v, j), (v ^ (1 << i), j), (v ^ (1 << j), i)
    ))
    for v in range(2**N)
    for i, j in combinations(range(N), 2)
    if not v & ((1 << i) | (1 << j))
}

GRAPH = sum(EDGE_BITS[v, i] for i, sites in enumerate(LOWER_ENDPOINTS) for v in sites)


def empty_faces(graph):
    return [name for name, mask in FACES.items() if graph & mask == 0]


def completions(graph, axis):
    """All best one-axis completions under (edge count, negative empty-face count)."""
    bits = [EDGE_BITS[e] for e in EDGES if e[1] == axis]
    axis_mask = sum(bits)
    fixed = graph & ~axis_mask
    records = []
    best = (-1, -len(FACES))
    masks = [mask for mask in FACES.values() if mask & axis_mask]
    assert len(masks) == (N - 1) * 2 ** (N - 2)
    forbidden = [mask & axis_mask for mask in masks if fixed & mask == mask & ~axis_mask]
    uncovered = [mask & axis_mask for mask in masks if fixed & mask == 0]
    fixed_empty = sum(not graph & mask for mask in FACES.values() if not mask & axis_mask)
    for count in range(len(bits), -1, -1):
        for choice in combinations(bits, count):
            crossing = sum(choice)
            if any(crossing & pair == pair for pair in forbidden):
                continue
            empty = fixed_empty + sum(not crossing & pair for pair in uncovered)
            score = (fixed.bit_count() + count, -empty)
            if score > best:
                best, records = score, []
            if score == best:
                records.append(fixed | crossing)
        if records:
            break
    return best, records


def main():
    assert all(GRAPH & mask != mask for mask in FACES.values())
    assert GRAPH.bit_count() == 51 and len(empty_faces(GRAPH)) == 1
    print("empty face (lower vertex, directions)", empty_faces(GRAPH))
    for axis in range(N):
        best, options = completions(GRAPH, axis)
        assert GRAPH in options and best == (51, -1)
        print("axis", axis, "best score", best, "number of optima", len(options))

    # Check whether one neutral change can unlock a strict improvement.
    for i in range(N):
        _, options = completions(GRAPH, i)
        for other in options:
            if other == GRAPH:
                continue
            for j in range(N):
                best, next_options = completions(other, j)
                if best[0] >= 51 and best[1] == 0:
                    print("neutral move then improvement", i, j, hex(other), hex(next_options[0]), best)
                    return


if __name__ == "__main__":
    main()
