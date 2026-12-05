"""One-move optima for the 45 Q5 orbit representatives in the W58 catalogue."""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha1
from itertools import combinations, permutations
import json
from pathlib import Path
import sys


def set_bits(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def cube(dimension):
    edges = [(v, i) for i in range(dimension) for v in range(1 << dimension)
             if not v & (1 << i)]
    index = {edge: k for k, edge in enumerate(edges)}
    faces = []
    for i, j in combinations(range(dimension), 2):
        for v in range(1 << dimension):
            if v & ((1 << i) | (1 << j)):
                continue
            cycle = [(v, i), (v ^ (1 << j), i), (v, j), (v ^ (1 << i), j)]
            faces.append(sum(1 << index[e] for e in cycle))
    return edges, faces


def embedded_masks(edges, representative, dimension):
    masks = set()
    for axes in permutations(range(5), dimension):
        for translation in range(1 << dimension):
            images = [translation ^ sum(((v >> i) & 1) << k for k, i in enumerate(axes))
                      for v in range(32)]
            moving = sum(1 << k for k, (v, i) in enumerate(edges)
                         if (representative >> images[v] ^
                             representative >> images[v ^ (1 << i)]) & 1)
            masks.add(moving)
    return sorted(masks)


@dataclass
class Template:
    mask: int
    edge_ids: list
    even: int
    pairs: list
    unchanged_faces: list


def prepare(mask, faces):
    edge_ids = list(set_bits(mask))
    local = {v: k for k, v in enumerate(edge_ids)}
    neighbors = [[] for _ in edge_ids]
    unchanged_faces, pairs = [], []
    for face in faces:
        moving = face & mask
        if not moving:
            unchanged_faces.append(face)
            continue
        u, v = (local[k] for k in set_bits(moving))
        neighbors[u].append(v)
        neighbors[v].append(u)
        pairs.append((u, v, face ^ moving))

    color = {}
    for root in range(len(edge_ids)):
        if root in color:
            continue
        color[root] = 0
        todo = [root]
        while todo:
            v = todo.pop()
            for w in neighbors[v]:
                if w not in color:
                    color[w] = 1 - color[v]
                    todo.append(w)
                assert color[v] != color[w]
    even = sum(1 << v for v in color if color[v] == 0)
    pairs = [(u, v, fixed) if color[u] == 0 else (v, u, fixed) for u, v, fixed in pairs]
    return Template(mask, edge_ids, even, pairs, unchanged_faces)


def optimum(graph, template, faces):
    if any(not (graph & face) for face in template.unchanged_faces):
        return None
    count = len(template.edge_ids)
    odd = ((1 << count) - 1) ^ template.even
    reach = [0] * count
    for u, v, fixed in template.pairs:
        if graph & fixed == fixed:
            reach[u] |= 1 << v
        elif not graph & fixed:
            reach[v] |= 1 << u
    for via in range(count):
        for u in range(count):
            if reach[u] & (1 << via):
                reach[u] |= reach[via]

    mate = {}

    def augment(u, seen):
        for v in set_bits(reach[u] & odd):
            if v in seen:
                continue
            seen.add(v)
            if v not in mate or augment(mate[v], seen):
                mate[v] = u
                return True
        return False

    for u in set_bits(template.even):
        augment(u, set())

    # Hall's maximum-deficiency set, built by alternating paths from free
    # left vertices, attains the variational optimum for the closure problem.
    left = template.even ^ sum(1 << u for u in mate.values())
    while True:
        neighbors = 0
        for u in set_bits(left):
            neighbors |= reach[u] & odd
        extended = left | sum(1 << mate[v] for v in set_bits(neighbors) if v in mate)
        if extended == left:
            break
        left = extended
    closure = left
    for u in set_bits(left):
        closure |= reach[u]
    selected = (closure & template.even) | (odd & ~closure)
    result = graph & ~template.mask
    for k in set_bits(selected):
        result |= 1 << template.edge_ids[k]

    assert not ((result ^ graph) & ~template.mask)
    assert (result & template.mask).bit_count() == count - len(mate)
    assert all(0 < (result & face) < face for face in faces)
    return result


FAMILIES = [
    ("whole direction", 1, 0x2, 968),
    ("corner", 2, 0x2, 1544),
    ("three-axis selector", 3, 0x2E, 1736),
    ("three-axis majority", 3, 0x8E, 1544),
    ("four-axis", 4, 0x1BD8, 1736),
]


def main(path):
    raw = path.read_bytes()
    blob = sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    assert blob == "648aad8406874f7f38946a9359296dfb18d5ef0e"
    rows = json.loads(raw)["witnesses"]
    assert len(rows) == 45 and sum(r["orbit_size"] for r in rows) == 1736
    edges, faces = cube(5)
    assert len(edges) == len(faces) == 80
    print(f"catalogue blob {blob}, 45 orbits, 1736 labeled starts")
    examples = {}
    maxima = {}
    corner_trap = None
    for name, dimension, representative, successes in FAMILIES:
        templates = [prepare(m, faces) for m in embedded_masks(edges, representative, dimension)]
        counts = Counter()
        feasible = 0
        for row in rows:
            graph = int(row["graph"], 16)
            assert graph.bit_count() == 55 and sum(not (graph & f) for f in faces) == 1
            assert all((graph & f) != f for f in faces)
            best_size = -1
            for template in templates:
                result = optimum(graph, template, faces)
                if result is None:
                    continue
                feasible += 1
                if result.bit_count() > best_size:
                    best_size = result.bit_count()
                    best_mask, best_result = template.mask, result
            counts[best_size] += row["orbit_size"]
            maxima[name, graph] = best_size
            if name == "whole direction":
                assert best_size == row["one_move_maximum"]
            if name == "corner" and best_size == 55 and corner_trap is None:
                corner_trap = graph
            if graph == corner_trap:
                examples[name] = [hex(graph), hex(best_mask), hex(best_result)]
        assert counts[56] == successes and set(counts) <= {55, 56}
        print(f"{name}: {len(templates)} masks, {feasible} feasible orbit-mask pairs, "
              f"55={counts[55]}, 56={counts[56]}")
    assert maxima["whole direction", corner_trap] == maxima["corner", corner_trap] == 55
    for name in ("three-axis selector", "four-axis"):
        initial, changed, final = examples[name]
        print(f"{name} witness: {initial} on {changed} gives {final}")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1
         else Path(__file__).with_name("q5_empty55_direction_paths.json"))
