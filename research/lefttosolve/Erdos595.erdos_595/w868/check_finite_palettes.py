"""Build the first finite rims and test all permitted spoke assignments."""

from dataclasses import dataclass
from itertools import product


@dataclass
class Rim:
    order: int
    edges: dict[tuple[int, int], int]


def mycielski(order, edges):
    enlarged = set(edges)
    for u, v in edges:
        enlarged.add((v, order + u))
        enlarged.add((u, order + v))
    enlarged.update((order + u, 2 * order) for u in range(order))
    return 2 * order + 1, enlarged


def add_colour(rim, colour):
    order, edges = 2, {(0, 1)}
    chromatic_number = 2
    while chromatic_number <= rim.order:
        order, edges = mycielski(order, edges)
        chromatic_number += 1

    labelled_edges = {}
    for row in range(order):
        offset = row * rim.order
        for (x, y), previous_colour in rim.edges.items():
            labelled_edges[(offset + x, offset + y)] = previous_colour
    for u, v in edges:
        for x in range(rim.order):
            labelled_edges[(u * rim.order + x, v * rim.order + x)] = colour
    return Rim(order * rim.order, labelled_edges)


def check_rim(rim, palette_size):
    neighbours = [set() for _ in range(rim.order)]
    for (x, y), colour in rim.edges.items():
        assert 0 <= x < y < rim.order
        assert 0 <= colour < palette_size
        neighbours[x].add(y)
        neighbours[y].add(x)
    assert all(not neighbours[x] & neighbours[y] for x, y in rim.edges)

    trials = 0
    for assignment in product(range(palette_size), repeat=rim.order):
        trials += 1
        assert any(
            assignment[x] == colour == assignment[y]
            for (x, y), colour in rim.edges.items()
        ), assignment
    assert trials == palette_size**rim.order
    return trials


if __name__ == "__main__":
    rim = Rim(1, {})
    for k in range(3):
        if k:
            rim = add_colour(rim, k - 1)
        assignments = check_rim(rim, k)
        print(f"k={k} vertices={rim.order} edges={len(rim.edges)} "
              f"assignments={assignments} safe=0")
