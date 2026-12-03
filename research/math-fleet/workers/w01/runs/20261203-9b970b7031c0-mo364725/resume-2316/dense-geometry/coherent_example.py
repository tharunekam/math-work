"""A simplicial mapping cone whose unique coherent component has no unit residual coordinate."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import json


class UnionFind:
    def __init__(self):
        self.parents = {}

    def find(self, x):
        parent = self.parents.setdefault(x, x)
        if x != parent:
            self.parents[x] = self.find(parent)
        return self.parents[x]

    def join(self, x, y):
        self.parents[self.find(x)] = self.find(y)


def simplices(facets):
    return {tuple(s) for t in facets for n in range(1, len(t) + 1) for s in combinations(t, n)}


def components(graph, vertices):
    remaining = set(vertices)
    count = 0
    while remaining:
        todo = [remaining.pop()]
        while todo:
            for v in graph[todo.pop()]:
                if v in remaining:
                    remaining.remove(v)
                    todo.append(v)
        count += 1
    return count


def build():
    specs = [(0, i, 3) for i in range(4)] + [(1, i, 4) for i in range(3)]
    uf = UnionFind()
    for corridor in range(12):
        for k in range(4):
            x = (0, corridor // 3, (3 * (corridor % 3) + k) % 9)
            y = (1, corridor // 4, (3 * (corridor % 4) + k) % 12)
            uf.join(x, y)
    source, target, vertex_map = set(), set(), {}

    def add_triangle(source_vertices, target_vertices):
        for v, w in zip(source_vertices, target_vertices):
            assert v not in vertex_map or vertex_map[v] == w
            vertex_map[v] = w
        assert len(set(source_vertices)) == 3 and len(set(target_vertices)) == 3
        source.add(tuple(sorted(source_vertices)))
        target.add(tuple(sorted(target_vertices)))

    for side, disk, degree in specs:
        for k in range(3 * degree):
            nxt = (k + 1) % (3 * degree)
            b = ('b', *uf.find((side, disk, k)))
            bn = ('b', *uf.find((side, disk, nxt)))
            x, xn = ('r', side, disk, k), ('r', side, disk, nxt)
            c = ('c', side, disk)
            tb, tbn = ('b', k % 3), ('b', nxt % 3)
            tx, txn, tc = ('r', side, k), ('r', side, nxt), ('c', side)
            add_triangle([b, bn, xn], [tb, tbn, txn])
            add_triangle([b, x, xn], [tb, tx, txn])
            add_triangle([c, x, xn], [tc, tx, txn])
    return source, target, vertex_map


def verify():
    source, target, f = build()
    sf = simplices(source)
    tf = simplices(target)
    counts = Counter(map(len, sf))
    assert counts[1] - counts[2] + counts[3] == 2
    adjacency = defaultdict(set)
    links = defaultdict(lambda: defaultdict(set))
    for t in source:
        for v in t:
            a, b = sorted(set(t) - {v})
            adjacency[v].update((a, b))
            links[v][a].add(b)
            links[v][b].add(a)
    assert components(adjacency, adjacency) == 1
    for g in links.values():
        assert all(len(ns) == 2 for ns in g.values()) and components(g, g) == 1
    # Barycentres of the upper and lower complexes have disjoint integer labels.
    lower = {t: j for j, t in enumerate(sorted(tf, key=lambda t: (len(t), t)))}
    upper = {t: j + len(tf) for j, t in enumerate(sorted(sf, key=lambda t: (len(t), t)))}
    apex = len(sf) + len(tf)
    facets = set()
    for t in source:
        for a, b, c in permutations(t):
            flags = [(a,), tuple(sorted((a, b))), t]
            u = [upper[z] for z in flags]
            v = [lower[tuple(sorted(f[x] for x in z))] for z in flags]
            for i in range(3):
                facets.add(tuple(sorted(v[:i + 1] + u[i:])))
            facets.add(tuple(sorted([apex] + u)))
    assert len(facets) == 24 * len(source)
    incidence = defaultdict(list)
    for t in facets:
        for i in range(4):
            incidence[t[:i] + t[i+1:]].append((t, (-1) ** i))
    graph = defaultdict(list)
    for terms in incidence.values():
        if len(terms) == 2:
            (a, x), (b, y) = terms
            graph[a].append((b, -x * y))
            graph[b].append((a, -x * y))
    root = min(facets)
    signs = {root: 1}
    todo = [root]
    while todo:
        t = todo.pop()
        for u, s in graph[t]:
            desired = signs[t] * s
            if u in signs:
                assert signs[u] == desired
            else:
                signs[u] = desired
                todo.append(u)
    assert len(signs) == len(facets)
    degrees = Counter(len(x) for x in incidence.values())
    residual = Counter(abs(sum(signs[t] * x for t, x in terms))
                       for terms in incidence.values() if len(terms) > 2)
    assert degrees[1] == 0 and set(residual) == {3, 4}
    assert sum(residual.values()) == len(target) * 6
    # Verify a full unit minor by cutting one connected corridor on a base edge.
    common_edge = {lower[(('b', 0),)], lower[(('b', 0), ('b', 1))]}
    edge_tets = {t for t in facets if common_edge.issubset(t)}
    edge_graph = defaultdict(set)
    terminals = {}
    for face, terms in incidence.items():
        if common_edge.issubset(face):
            if len(terms) == 2:
                (a, _), (b, _) = terms
                edge_graph[a].add(b)
                edge_graph[b].add(a)
            else:
                for t, _ in terms:
                    terminals.setdefault(t, []).append(face)
    remaining = set(edge_tets)
    cut_certificate = None
    while remaining and cut_certificate is None:
        start = min(remaining)
        corridor, todo = {start}, [start]
        remaining.remove(start)
        while todo:
            for u in edge_graph[todo.pop()] & remaining:
                remaining.remove(u)
                corridor.add(u)
                todo.append(u)
        labels = [h for t in corridor for h in terminals.get(t, [])]
        if len(labels) != 2 or sorted(len(incidence[h]) for h in labels) != [3, 4]:
            continue
        outside = facets - corridor
        outroot = min(outside)
        reached, todo = {outroot}, [outroot]
        while todo:
            for u, _ in graph[todo.pop()]:
                if u in outside and u not in reached:
                    reached.add(u)
                    todo.append(u)
        if reached != outside:
            continue
        labels.sort(key=lambda h: len(incidence[h]))
        block = [[sum(signs[t]*x for t,x in incidence[h] if t in part)
                  for part in (corridor, outside)] for h in labels]
        d = block[0][0]*block[1][1] - block[0][1]*block[1][0]
        if abs(d) == 1:
            cut_certificate = dict(corridor_tetrahedra=len(corridor),
                                   complement_tetrahedra=len(outside), two_branch_rows=labels,
                                   signed_residual_minor=block, signed_determinant=d)
    assert cut_certificate is not None
    return dict(source_f_vector=[counts[i] for i in range(1, 4)],
                source_vertex_links_all_circles=True,
                target_triangle_count=len(target),
                cone_tetrahedra=len(facets),
                triangle_degree_histogram=dict(sorted(degrees.items())),
                coherent_components=1, anchored_components=0, noncoherent_components=0,
                absolute_coherent_branch_residual=dict(sorted(residual.items())),
                full_unit_minor_witness=cut_certificate)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
