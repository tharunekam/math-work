"""Compare the closed stripe-charge criterion with direct sums of cell residues."""
from collections import Counter
from itertools import product
import json


def point(row, col):
    def axis(x, y):
        sign = 1 if y % 2 == 0 else -1
        return tuple(sign * (int(x % 3 == k) - int(x % 3 == 2)) for k in (0, 1))
    return axis(row, col) + axis(col, row)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def ball(h, x, y):
    return max(abs(x), abs(y), abs(x - y)) <= h and (h != 1 or (x, y) != (0, 0))


def axis_range(h):
    return {(x, y) for x in range(-h, h + 1) for y in range(-h, h + 1) if ball(h, x, y)}


def replay():
    unit = {point(r, c) for r, c in product(range(6), repeat=2)}
    assert len(unit) == 36
    expected = {(0, 0, 0, 0)}
    joint_counts = []
    for h in range(5):
        axis = axis_range(h)
        assert expected == {a + b for a, b in product(axis, repeat=2)}
        joint_counts.append(len(expected))
        if h < 4:
            expected = {add(q, u) for q in expected for u in unit}
    directions = {s[:2] for s in unit}
    reachable = {(0, 0)}
    for h in range(31):
        assert reachable == axis_range(h)
        assert len(reachable) == (6 if h == 1 else 3 * h * (h + 1) + 1)
        if h < 30:
            reachable = {add(a, b) for a in reachable for b in directions}

    patterns = (((0, 0), (0, 2)), ((0, 0), (2, 0)),
                ((0, 3), (3, 2)), ((2, 3), (3, 0)))
    corner_flags = ((False, False), (False, True), (True, False), (True, True))
    counts = []
    for phase in range(6):
        n = 18 + phase
        target = tuple(map(sum, zip(*(point(r, c) for r, c in product(range(n), repeat=2)))))
        scores = []
        for high_row, high_col in corner_flags:
            scores.append([add(*(point(n-1-r if high_row else r, n-1-c if high_col else c)
                                 for r, c in pair)) for pair in patterns])
        minimum = Counter()
        viable = [0] * 4
        for selected in product(*scores):
            differences = tuple(a - sum(b) for a, b in zip(target, zip(*selected)))
            x, y, u, v = differences
            def possible(h):
                return ball(h, x, y) and ball(h, u, v)
            k = next(h for h in range(20) if possible(h))
            minimum[k] += 1
            for h in range(4):
                viable[h] += int(possible(h))
        assert sum(minimum.values()) == 256
        counts.append(dict(side_mod_six=phase, target=target, viable=viable,
                           minimum_residual_holes=dict(sorted(minimum.items()))))
    assert [r["viable"][2:] for r in counts] == [
        [192, 224], [2, 30], [112, 224], [84, 148], [112, 224], [96, 190]]
    return dict(joint_signature_counts=joint_counts, axis_radius_checked=30,
                corner_layouts=len(counts) * 256, phases=counts)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
