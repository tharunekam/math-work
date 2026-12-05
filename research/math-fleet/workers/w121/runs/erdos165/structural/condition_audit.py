"""Verify the path-packing deletion bound and Shearer conditioning identity exactly."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations
import json

from audit import adjacency, partitions, quotient, score, triangle_free


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def trianglefree_types(n):
    edges = list(combinations(range(n), 2))
    edge_number = {e: k for k, e in enumerate(edges)}
    seen = set()
    for code in range(1 << len(edges)):
        if code in seen:
            continue
        chosen = [edges[k] for k in indices(code)]
        graph = adjacency(n, chosen)
        if not triangle_free(graph):
            continue
        for perm in permutations(range(n)):
            changed = [tuple(sorted((perm[a], perm[b]))) for a,b in chosen]
            seen.add(sum(1 << edge_number[e] for e in changed))
        yield graph


def path_packing(graph, u, v):
    """Maximum matching between the exclusive neighborhoods of nonadjacent u,v."""
    left = list(indices(graph[u] & ~graph[v]))
    right = graph[v] & ~graph[u]
    owner = {}

    def augment(x, visited):
        for y in indices(graph[x] & right):
            if y in visited:
                continue
            visited.add(y)
            if y not in owner or augment(owner[y], visited):
                owner[y] = x
                return True
        return False

    return sum(augment(x, set()) for x in left)


def fibre_packing(part, vertices, paths):
    """Exact maximum combined path weight over disjoint pairs in the same fibre."""
    @cache
    def solve(mask):
        if not mask:
            return 0
        first = next(indices(mask))
        others = mask ^ (1 << first)
        result = solve(others)
        for second in indices(others):
            if part[first] == part[second]:
                pair = (vertices[first], vertices[second])
                result = max(result, paths[pair] + solve(others ^ (1 << second)))
        return result

    return solve((1 << len(vertices)) - 1)


def regular_identity(graph):
    n = len(graph)
    d = graph[0].bit_count()
    if d == 0 or any(mask.bit_count() != d for mask in graph):
        return {}
    delta = score(d-1) - score(d)
    assert 1 - (d+1)*score(d) + d*(d-1)*delta == 0
    profile = []
    for v in range(n):
        survive = ((1 << n) - 1) ^ (1 << v) ^ graph[v]
        codes = [(graph[x] & graph[v]).bit_count() for x in indices(survive)]
        assert sum(codes) == d*(d-1)
        gain = 1 + sum(score((graph[x] & survive).bit_count()) for x in indices(survive)) - n*score(d)
        correction = sum(score(d-c)-score(d)-c*delta for c in codes)
        assert gain == correction
        if not any(c > 1 for c in codes):
            assert gain == 0
        profile.append((gain, max(codes, default=0)))
    return {'per_vertex':profile}


def audit():
    counts = Counter()
    for n in range(7):
        parts = {k:list(partitions(k)) for k in range(n+1)}
        for graph in trianglefree_types(n):
            counts['triangle_free_isomorphism_types'] += 1
            cap = max((mask.bit_count() for mask in graph), default=0)
            paths = {(i,j):path_packing(graph,i,j) for i,j in combinations(range(n),2)
                     if not graph[i] >> j & 1}
            for smask in range(1 << n):
                vertices = list(indices(smask))
                subgraph = adjacency(len(vertices), [(i,j) for i,j in combinations(range(len(vertices)),2)
                                                      if graph[vertices[i]] >> vertices[j] & 1])
                counts['deletion_sets'] += 1
                for part in parts[len(vertices)]:
                    counts['partitions'] += 1
                    image = quotient(subgraph, part)
                    if image is None or not triangle_free(image):
                        continue
                    counts['triangle_free_quotients'] += 1
                    weight = fibre_packing(part, vertices, paths)
                    budget = sum((graph[x] & smask).bit_count() for x in range(n) if not smask >> x & 1)
                    assert weight <= budget <= cap * (n-len(vertices))
                    if weight:
                        counts['positive_packing_weight'] += 1
            if n and (run := regular_identity(graph)):
                counts['regular_graphs_positive_degree'] += 1
                counts['regular_vertex_conditionings'] += n
                counts['conditionings_with_zero_correction'] += sum(g==0 for g,_ in run['per_vertex'])
    petersen_vertices = list(combinations(range(5),2))
    petersen = adjacency(10, [(i,j) for i,j in combinations(range(10),2)
                              if not set(petersen_vertices[i]) & set(petersen_vertices[j])])
    ladder = adjacency(8,[(i,(i+1)%8) for i in range(8)]+[(i,i+4) for i in range(4)])
    k33 = adjacency(6,[(i,j) for i in range(3) for j in range(3,6)])
    examples = {}
    for name, graph in [('Petersen',petersen),('Wagner',ladder),('K3,3',k33)]:
        vals = [path_packing(graph,u,v) for u,v in combinations(range(len(graph)),2)
                if not graph[u]>>v&1]
        gains = regular_identity(graph)['per_vertex']
        examples[name] = {'degree':graph[0].bit_count(),'min_path_packing':min(vals),
                          'max_path_packing':max(vals),'gain':sorted({str(g) for g,_ in gains})}
    return {'counts':dict(counts),'examples':examples}


if __name__ == '__main__':
    print(json.dumps(audit(),indent=2,sort_keys=True))
