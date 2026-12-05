"""Verify Q6 edge masks and all 17 parity-switched Q8 lifts by literal cube traversal."""
from collections import Counter
from itertools import combinations
import json


Q6_MASKS = {
    128: 'fff00ffff87ff78f8ff77ff87ff88ff73cc3c33cc33c3cc3',
    129: 'b6bd9ee7e9727e97dbbd6d6be76d9edb5b7ef6977ad39dde',
    130: '36cbd63d69efcbb6dea7bd7bd3bd7efcbd76e79fd6edbd69',
    131: 'e79e79e697fee6796bfdbd1eb56bd6bd79a76fdbeff179bd',
    132: '1ee3e7796dfbe39ef69fbd7ebdf6e79fd36d7ef9b6cbdb69',
}


def cube_edges(n):
    return [(x, x | (1 << i)) for i in range(n)
            for x in range(1 << n) if not x & (1 << i)]


def inspect(n, graph, count, low):
    vertices = 1 << n
    universe = cube_edges(n)
    if len(graph) != count or not graph.issubset(universe):
        raise ValueError('invalid edge set')
    degrees = [0] * vertices
    for x, y in graph:
        degrees[x] += 1
        degrees[y] += 1
    if any(d not in (low, low+1) for d in degrees):
        raise ValueError('degree outside the promised interval')
    faces = Counter()
    for i, j in combinations(range(n), 2):
        for x in range(vertices):
            if x & ((1 << i) | (1 << j)):
                continue
            a, b = x | (1 << i), x | (1 << j)
            corner = a | b
            sides = ((x,a), (x,b), (a,corner), (b,corner))
            faces[sum(edge in graph for edge in sides)] += 1
    if faces[4]:
        raise ValueError('retained square')
    if faces[0]:
        raise ValueError('uncovered square')
    if sum(faces.values()) != n*(n-1)*vertices//8:
        raise ValueError('incomplete face traversal')
    mask = sum(1 << k for k, e in enumerate(universe) if e in graph)
    return dict(edges=count, degree_histogram=dict(sorted(Counter(degrees).items())),
                face_histogram=[faces[i] for i in range(5)],
                mask=format(mask, f'0{len(universe)//4}x'))


def lift(layers):
    graph = set()
    for s, edges in enumerate(layers):
        offset = s << 6
        graph.update((x | offset, y | offset) for x, y in edges)
    for x in range(64):
        direction = 6 + x.bit_count()%2
        for s in range(4):
            y = (s << 6) | x
            if not y & (1 << direction):
                graph.add((y, y | (1 << direction)))
    return graph


def main():
    edges = cube_edges(6)
    q6 = {}
    sixes = []
    for count, text in Q6_MASKS.items():
        mask = int(text,16)
        q6[count] = {edge for k, edge in enumerate(edges) if mask & (1 << k)}
        report = inspect(6, q6[count], count, 4)
        if report['mask'] != text:
            raise ValueError('incorrect mask length or encoding')
        sixes.append(report)
    eights = []
    for excess in range(17):
        q, r = divmod(excess,4)
        counts = [128+q+(s<r) for s in range(4)]
        report = inspect(8, lift([q6[n] for n in counts]), 640+excess, 5)
        report['layer_edge_counts'] = counts
        eights.append(report)
    print(json.dumps(dict(Q6=sixes, Q8=eights), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
