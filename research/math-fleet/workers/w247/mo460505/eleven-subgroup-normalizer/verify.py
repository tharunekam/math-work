"""Check every order-55 frame in a Steiner 2-(66,6,1) design."""
from itertools import combinations


def translate(point, rotation, displacement):
    multiplier = pow(3, rotation, 11)
    layer, value = divmod(point, 11)
    if layer != 5:
        layer = (layer + rotation) % 5
    return 11 * layer + (multiplier * value + displacement) % 11


group = [
    [translate(point, rotation, shift) for point in range(66)]
    for rotation in range(5)
    for shift in range(11)
]
pair_orbit = {}
for left, right in combinations(range(66), 2):
    if (left, right) in pair_orbit:
        continue
    images = {tuple(sorted((g[left], g[right]))) for g in group}
    assert len(images) == 55
    index = len(pair_orbit) // 55
    pair_orbit.update((pair, index) for pair in images)
assert len(pair_orbit) == 2145


def column(left, right):
    return pair_orbit[tuple(sorted((left, right)))]


def partial_patterns(points, size, available, start=()):
    """Emit exactly the blocks using distinct available pair columns."""
    chosen = list(start)
    occupied = {column(x, y) for x, y in combinations(start, 2)}
    if not occupied <= available:
        return

    def visit(at):
        if len(chosen) == size:
            yield tuple(chosen), frozenset(occupied)
            return
        missing = size - len(chosen)
        for index in range(at, len(points) + 1 - missing):
            point = points[index]
            new = {column(point, old) for old in chosen}
            if len(new) != len(chosen) or new & occupied or not new <= available:
                continue
            chosen.append(point)
            occupied.update(new)
            yield from visit(index + 1)
            occupied.difference_update(new)
            chosen.pop()

    yield from visit(0)


def frame_columns(t):
    row = [55] + [11 * layer + pow(3, layer, 11) * t % 11 for layer in range(5)]
    counts = {}
    for x, y in combinations(row, 2):
        c = column(x, y)
        counts[c] = counts.get(c, 0) + 1
    assert sorted(counts.values()) == [5, 5, 5]
    return frozenset(counts)


def test_frame(frame):
    removed = set().union(*(frame_columns(t) for t in frame))
    assert len(removed) == 9
    available = set(range(39)) - removed
    first = list(partial_patterns(range(55), 6, available, (55, 56)))
    second = set()
    for row, occupied in partial_patterns(range(1, 55), 6, available, (0,)):
        # The six translates containing zero describe the same regular orbit.
        canonical = min(tuple(sorted(g[x] for x in row)) for g in group)
        second.add((canonical, occupied))
    covers = [
        (a, b)
        for a, left in first
        for b, right in second
        if left.isdisjoint(right)
    ]
    return len(first), len(second), len(covers)


def main():
    checked = set()
    results = []
    for frame in combinations(range(11), 3):
        if frame in checked:
            continue
        orbit = {
            tuple(sorted((multiplier * x + shift) % 11 for x in frame))
            for multiplier in range(1, 11)
            for shift in range(11)
        }
        checked.update(orbit)
        results.append((frame, len(orbit), test_frame(frame)))
    assert len(checked) == 165
    assert results == [((0, 1, 2), 55, (7, 17, 0)), ((0, 1, 3), 110, (2, 11, 0))]
    print(results)


if __name__ == "__main__":
    main()
