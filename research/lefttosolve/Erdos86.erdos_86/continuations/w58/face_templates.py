"""Enumerate primitive bipartite face-exchange masks on cubes of dimension at most four."""
from itertools import combinations, permutations


def classify(dimension):
    n = dimension
    vertices = range(1 << n)
    edges = [(v, i) for i in range(n) for v in vertices if not (v >> i & 1)]
    edge_id = {e: k for k, e in enumerate(edges)}
    faces = []
    for i, j in combinations(range(n), 2):
        for v in vertices:
            if v & ((1 << i) | (1 << j)):
                continue
            square = [(v, i), (v ^ (1 << j), i), (v, j), (v ^ (1 << i), j)]
            faces.append(sum(1 << edge_id[e] for e in square))
    axes = [sum(1 << k for k, (v, i) in enumerate(edges) if i == d) for d in range(n)]

    def primitive(mask):
        return all(mask & direction for direction in axes)

    def bipartite(mask):
        adj = {k: [] for k in range(len(edges)) if mask >> k & 1}
        for face in faces:
            moving = mask & face
            if moving.bit_count() > 2:
                return False
            if moving:
                assert moving.bit_count() == 2
                low = moving & -moving
                a = low.bit_length() - 1
                b = (moving ^ low).bit_length() - 1
                adj[a].append(b)
                adj[b].append(a)
        colors = {}
        for root in adj:
            if root in colors:
                continue
            colors[root] = 0
            stack = [root]
            while stack:
                v = stack.pop()
                for w in adj[v]:
                    if w not in colors:
                        colors[w] = 1 - colors[v]
                        stack.append(w)
                    elif colors[v] == colors[w]:
                        return False
        return True

    def boundary(vertex_mask):
        return sum(1 << k for k, (v, i) in enumerate(edges)
                   if (vertex_mask >> v ^ vertex_mask >> (v ^ (1 << i))) & 1)

    def orbit(vertex_mask):
        result = set()
        for p in permutations(range(n)):
            for t in vertices:
                image = 0
                for v in vertices:
                    if vertex_mask >> v & 1:
                        w = t ^ sum(((v >> i) & 1) << p[i] for i in range(n))
                        image |= 1 << w
                if image & 1:
                    image ^= (1 << (1 << n)) - 1
                result.add(image)
        return result

    accepted = set()
    for vertex_mask in range(0, 1 << (1 << n), 2):
        mask = boundary(vertex_mask)
        if primitive(mask) and bipartite(mask):
            accepted.add(vertex_mask)
    representatives = []
    parity = sum((v.bit_count() % 2) << v for v in vertices)
    while accepted:
        vertex_mask = min(accepted)
        equivalent = orbit(vertex_mask)
        assert equivalent <= accepted
        accepted.difference_update(equivalent)
        moving = boundary(vertex_mask)
        move_degrees = [sum((vertex_mask >> v ^ vertex_mask >> (v ^ (1 << i))) & 1
                            for i in range(n)) for v in vertices]
        dual_function = vertex_mask ^ parity
        translated = sum(((vertex_mask >> (v ^ 3)) & 1) << v for v in vertices) if n >= 2 else 0
        dual_by_translation = (n >= 2 and
                               translated in (dual_function, dual_function ^ ((1 << (1 << n)) - 1)))
        representatives.append((hex(vertex_mask), moving.bit_count(), len(equivalent),
                                (min(move_degrees), max(move_degrees)), dual_by_translation))
    return representatives


if __name__ == "__main__":
    expected = {
        1: [("0x2", 1, 1, (1, 1), False)],
        2: [("0x2", 2, 4, (0, 2), True)],
        3: [("0x2e", 6, 12, (1, 2), True), ("0x8e", 6, 4, (0, 2), False)],
        4: [("0x1bd8", 16, 12, (2, 2), True)],
    }
    for dimension, entries in expected.items():
        census = classify(dimension)
        assert census == entries
        print(dimension, census)
