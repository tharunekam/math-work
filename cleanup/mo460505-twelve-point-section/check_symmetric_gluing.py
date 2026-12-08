"""Verify a 30-point set of block traces with a specified involution."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def canonical(points):
    return tuple(sorted(points))


def all_pairs_once(blocks, points):
    actual = Counter(canonical(edge) for block in blocks for edge in combinations(block, 2))
    assert actual == Counter(combinations(sorted(points), 2))


def colored_automorphisms(factors, vertices):
    """Map vertices in order. Every newly mapped edge forces its color image."""
    index = {x: i for i, x in enumerate(vertices)}
    n = len(vertices)
    edge_color = [[None] * n for _ in vertices]
    for color, matching in enumerate(factors):
        for x, y in matching:
            if x in index and y in index:
                i, j = index[x], index[y]
                edge_color[i][j] = edge_color[j][i] = color

    result = set()

    def extend(image, color_map):
        u = len(image)
        if u == n:
            assert len(color_map) == 13
            result.add((tuple(vertices[j] for j in image), tuple(color_map[i] for i in range(13))))
            return
        for v in range(n):
            if v in image:
                continue
            trial = color_map.copy()
            for i, j in enumerate(image):
                source, target = edge_color[u][i], edge_color[v][j]
                if source in trial and trial[source] != target:
                    break
                trial[source] = target
            else:
                if len(set(trial.values())) == len(trial):
                    extend((*image, v), trial)

    extend((), {})
    return result


def verify(data):
    factors = data["factors"]
    section = [canonical(t) for t in data["section"]]
    colors = data["color_involution"]
    holes = data["holes"]
    assert len(factors) == len(colors) == 13 and holes == [2, 3]
    assert len(set(section)) == len(section) == 26 and all(len(t) == 3 for t in section)
    all_pairs_once(section, range(13))
    assert {canonical(colors[x] for x in t) for t in section} == set(section)
    pasches = 0
    for four in combinations(section, 4):
        multiplicities = Counter(x for triple in four for x in triple)
        if sorted(multiplicities.values()) == [2] * 6:
            pasches += 1
    assert pasches == 8
    assert sorted(colors) == list(range(13)) and all(colors[colors[i]] == i for i in range(13))
    assert {i for i in range(13) if colors[i] == i} == {3, 5, 10}

    for i, matching in enumerate(factors):
        assert len(matching) == 7 and all(len(edge) == 2 for edge in matching)
        assert sorted(x for edge in matching for x in edge) == list(range(14))
        assert {canonical((a ^ 1, b ^ 1)) for a, b in matching} == {canonical(e) for e in factors[colors[i]]}
    all_pairs_once((edge for matching in factors for edge in matching), range(14))
    survivors = sorted(set(range(14)).difference(holes))
    for vertices in (list(range(14)), survivors):
        assert colored_automorphisms(factors, vertices) == {
            (tuple(vertices), tuple(range(13))),
            (tuple(x ^ 1 for x in vertices), tuple(colors)),
        }
    print("The section has eight Pasch configurations and each of the 91 edges has one color.")
    print("The full and punctured colored graphs each have exactly two color-permuting automorphisms.")

    grid = [[canonical(x for x in pair if x in survivors) for pair in row] for row in factors]
    empty, = [7*s + j for s, row in enumerate(grid) for j, fiber in enumerate(row) if not fiber]
    assert empty // 7 == 10
    labels = [
        7*colors[s] + grid[colors[s]].index(canonical(x ^ 1 for x in fiber))
        for s, row in enumerate(grid) for fiber in row
    ]
    labels.extend(91 + section.index(canonical(colors[x] for x in t)) for t in section)
    assert sorted(labels) == list(range(117))
    masks = [int(raw, 16) for raw in data["witness"]]
    assert len(masks) == 5 and all(0 <= m < 1 << 117 and not (m & (1 << empty)) for m in masks)
    traces = [{empty} | {j for j in range(117) if mask & (1 << j)} for mask in masks]
    assert [traces.index({labels[j] for j in row}) for row in traces] == [0, 2, 1, 4, 3]
    assert all(a & b == {empty} for a, b in combinations(traces, 2))

    physical = [[s] + [13 + survivors.index(x) for x in fiber]
                for s, row in enumerate(grid) for fiber in row] + [list(t) for t in section]
    for i, trace in enumerate(traces):
        assert sum(b >= 91 for b in trace) == (2 if i == 0 else 1)
        assert sorted(x for b in trace for x in physical[b] if x < 25) == list(range(25))
        for b in trace:
            physical[b].append(25 + i)
    assert all(len(b) <= 6 for b in physical)
    all_pairs_once(physical, range(30))
    print("All 435 pairs on the 30 points occur once. The five traces have orbit sizes 1, 2, 2.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    verify(json.loads(parser.parse_args().certificate.read_text()))
