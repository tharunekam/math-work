"""Reconstruct each raw color family of the seven-vertex Paley replacement."""

from itertools import combinations
import json


def red(i, j):
    return (i - j) % 17 in {1, 2, 4, 8, 9, 13, 15, 16}


def main():
    source = range(17)
    for four in combinations(source, 4):
        assert len({red(i, j) for i, j in combinations(four, 2)}) == 2
    mixed = [v for v in source if v != 0 and v != 1 and red(0, v) and not red(1, v)]
    assert mixed == [4, 8, 13, 15]
    labels = [0, 1, 4, 4, 13, 8, 15]
    old = 2
    vertices = range(len(labels))
    cross = {(old, j): j - 3 for j in range(3, 7)}
    raw = {False: set(), True: set()}
    for four in combinations(vertices, 4):
        edges = list(combinations(four, 2))
        colors = {red(labels[i], labels[j]) for i, j in edges if (i, j) not in cross}
        if len(colors) == 1:
            rectangle = sum(1 << cross[e] for e in edges if e in cross)
            assert rectangle
            raw[colors.pop()].add(rectangle)
    assert raw[True] == {3, 5, 10}
    assert raw[False] == {6, 9, 12}
    good = []
    for mask in range(16):
        graph = {e: (not bool(mask >> cross[e] & 1)) if e in cross else red(labels[e[0]], labels[e[1]])
                 for e in combinations(vertices, 2)}
        forbidden = {color: False for color in (False, True)}
        for four in combinations(vertices, 4):
            colors = {graph[e] for e in combinations(four, 2)}
            if len(colors) == 1:
                forbidden[colors.pop()] = True
        assert forbidden[True] == any(mask & e == 0 for e in raw[True])
        assert forbidden[False] == any(mask & e == e for e in raw[False])
        if not any(forbidden.values()):
            good.append(mask)
    assert good == [3]
    return dict(checked_source_four_subsets=2380, retained_anchors=[0,1], old_labels=[4],
                new_labels=labels[3:], mixed_neighborhood=mixed, checked_raw_four_subsets=35,
                red_clause_masks=sorted(raw[True]), blue_clause_masks=sorted(raw[False]),
                exact_color_checks=32, satisfying_blue_mask=good[0])


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
