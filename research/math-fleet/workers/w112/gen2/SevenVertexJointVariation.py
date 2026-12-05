"""Sharp seven-vertex failure of the joint-zero test for three chains.

MO-364725, W112. Each listed sorted triangle has its increasing orientation.
The exact integer triples are coefficients of three independent input chains.
Run with Python 3 and no additional packages.
"""

from collections import Counter, defaultdict

DATA = (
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


def main():
    faces = [f for f, _ in DATA]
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
    assert all(any(x) for _, x in DATA)
    totals = []
    for incident in incidences.values():
        boundary = [sum(sign * DATA[i][1][k] for i, sign in incident) for k in range(3)]
        totals.append(sum(abs(x) for x in boundary))
    assert set(totals) == {1}
    print(f"vertices={len(vertices)} edges={len(incidences)} triangles={len(faces)} chi=1")
    print(f"nonzero_joint_facet_vectors={len(DATA)} unit_variation_edges={len(totals)}")


if __name__ == "__main__":
    main()
