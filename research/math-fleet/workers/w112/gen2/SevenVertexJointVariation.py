"""Sharp physical joint-zero failures for three chains on seven vertices and two on nine.

MO-364725, W112. Each listed sorted triangle has its increasing orientation.
The exact integer triples are coefficients of three independent input chains.
Run with Python 3 and no additional packages.
"""

from collections import Counter, defaultdict

SEVEN = (
    ((0,1,4), (-1,-1,0)),
    ((1,4,6), (1,1,-1)),
    ((0,2,5), (1,0,1)),
    ((0,1,2), (1,0,0)),
    ((1,2,6), (-1,0,1)),
    ((2,4,5), (1,-1,1)),
    ((2,3,4), (1,-1,0)),
    ((2,3,6), (-1,1,1)),
    ((0,3,6), (0,-1,-1)),
    ((0,3,4), (0,1,0)),
    ((4,5,6), (0,1,-1)),
    ((0,5,6), (0,0,1)),
)


NINE = (
    ((0, 1, 5), (1, 0)),
    ((0, 4, 5), (-1, 0)),
    ((1, 2, 6), (1, 1)),
    ((1, 5, 6), (-1, -1)),
    ((2, 3, 7), (0, 1)),
    ((2, 6, 7), (0, -1)),
    ((0, 3, 4), (-1, 1)),
    ((0, 3, 7), (1, -1)),
    ((0, 1, 8), (-1, 0)),
    ((1, 2, 8), (-1, -1)),
    ((2, 3, 8), (0, -1)),
    ((3, 4, 8), (1, -1)),
    ((4, 5, 8), (1, 0)),
    ((5, 6, 8), (1, 1)),
    ((6, 7, 8), (0, 1)),
    ((0, 7, 8), (1, -1)),
)


def connected(edges):
    graph = defaultdict(set)
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    reached = set()
    stack = [next(iter(graph))]
    while stack:
        x = stack.pop()
        if x not in reached:
            reached.add(x)
            stack.extend(graph[x] - reached)
    return reached == set(graph)


def check(data, expected):
    faces = [f for f, _ in data]
    assert len(set(faces)) == len(faces)
    assert all(len(set(f)) == 3 and tuple(sorted(f)) == f for f in faces)
    vertices = sorted({v for f in faces for v in f})
    incidences = defaultdict(list)
    for i, f in enumerate(faces):
        for j in range(3):
            incidences[f[:j] + f[j + 1:]].append((i, (-1) ** j))
    assert all(len(lifts) == 2 for lifts in incidences.values())
    assert connected(incidences)
    for v in vertices:
        link = [tuple(x for x in f if x != v) for f in faces if v in f]
        assert connected(link)
        assert all(d == 2 for d in Counter(x for e in link for x in e).values())
    # A connected closed surface of Euler characteristic 1 is RP².
    assert len(vertices) - len(incidences) + len(faces) == 1
    assert all(any(x) for _, x in data)
    totals = []
    for incident in incidences.values():
        boundary = [sum(sign * data[i][1][k] for i, sign in incident) for k in range(len(data[0][1]))]
        totals.append(sum(abs(x) for x in boundary))
    assert Counter(totals) == expected
    print(f"vertices={len(vertices)} edges={len(incidences)} triangles={len(faces)} chi=1")
    print(f"nonzero_joint_facet_vectors={len(data)} edge_variation={sorted(Counter(totals).items())}")


if __name__ == "__main__":
    check(SEVEN, {1: 18})
    check(NINE, {0: 12, 1: 12})
