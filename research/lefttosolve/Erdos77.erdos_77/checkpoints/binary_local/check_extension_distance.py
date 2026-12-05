"""Exhaustive finite tests for critical Ramsey extension-neighborhood constraints."""
from itertools import combinations
from collections import Counter
import hashlib
import json
import platform

def config(n, graph_edges, r, b):
    e = {tuple(sorted(edge)) for edge in graph_edges}
    def cliques(size, red):
        return [sum(1 << x for x in s) for s in combinations(range(n), size)
                if all(((i, j) in e) == red for i, j in combinations(s, 2))]
    red2, blue2 = cliques(r + 2, True), cliques(b + 2, False)
    if red2 or blue2:
        return None
    red1, blue1 = cliques(r + 1, True), cliques(b + 1, False)
    red0, blue0 = cliques(r, True), cliques(b, False)
    univ = (1 << n) - 1
    feasible = [a for a in range(1 << n)
                if not any(s & a == s for s in red1)
                and not any(s & a == 0 for s in blue1)]
    diam = max(((a ^ z).bit_count() for a in feasible for z in feasible), default=0)
    for a in feasible:
        for z in feasible:
            rr, bb = a & z, univ ^ (a | z)
            assert any(s & rr == s for s in red0)
            assert any(s & bb == s for s in blue0)
            assert (a ^ z).bit_count() + r + b <= n
    assert 2 * n * len(feasible) <= (1 << n) * (n - r - b + 1)
    pair = next(((a,z) for a in feasible for z in feasible if (a^z).bit_count()==diam),None)
    return len(feasible), diam, len(feasible)**2, pair

def avoiding_labeled_graphs(n, k, l):
    """Adjoin the last vertex in label order; pruning is hereditary."""
    def extend(vertices, old_edges):
        if vertices == n:
            yield old_edges
            return
        def cliques(size, red):
            return [sum(1 << x for x in s) for s in combinations(range(vertices),size)
                    if all(((i,j) in old_edges)==red for i,j in combinations(s,2))]
        red, blue = cliques(k-1,True), cliques(l-1,False)
        for row in range(1 << vertices):
            if any(s & row == s for s in red) or any(s & row == 0 for s in blue):
                continue
            yield from extend(vertices+1, old_edges | {(i,vertices) for i in range(vertices) if row >> i & 1})
    yield from extend(0,set())

def test_graphs(n, k, l):
    hist = Counter()
    witness = []
    best = -1
    largest_diameter = 0
    pairs = 0
    diameter_witness = None
    records = hashlib.sha256()
    for graph in avoiding_labeled_graphs(n,k,l):
        index = sum(1 << (j*(j-1)//2 + i) for i,j in graph)
        result = config(n,graph,k-2,l-2)
        assert result is not None
        size,diam,count,pair = result
        if pair is not None and (diameter_witness is None or diam > largest_diameter):
            diameter_witness = dict(old_graph_edge_mask=index,red_neighbor_masks=list(pair),
                                    common_red_vertices=pair[0]&pair[1],
                                    common_blue_vertices=((1<<n)-1)^(pair[0]|pair[1]))
        hist[size] += 1
        largest_diameter = max(largest_diameter,diam)
        pairs += count
        records.update(f'{index} {size} {diam} {count}\\n'.encode())
        if size > best:
            best, witness = size, [index]
        elif size == best and len(witness)<10:
            witness.append(index)
    return dict(graph_order=n, red_forbidden=k, blue_forbidden=l,
                order_source="all labeled graphs, by canonical last-vertex extension and hereditary pruning",
                old_avoiders=sum(hist.values()), with_admissible_pattern=sum(hist.values())-hist[0],
                ordered_extension_pairs_tested=pairs,
                feasible_pattern_count_histogram=dict(sorted(hist.items())),
                largest_feasible_family=best,first_ten_maximizing_edge_masks=witness,
                edge_encoding="bit j*(j-1)/2+i for edge i<j",
                largest_realized_diameter=largest_diameter,diameter_witness=diameter_witness,sample_fingerprint=records.hexdigest())

def test_all_families(n):
    size = 1 << n
    maxima = [0] * (n + 1)
    count = [0] * (n + 1)
    for mask in range(1 << size):
        points = [x for x in range(size) if (mask >> x) & 1]
        diameter = max(((x ^ y).bit_count() for x, y in combinations(points, 2)), default=0)
        for t in range(1, n - diameter + 1):
            assert (2*n)*len(points) <= size * (n-t+1)
            count[t] += 1
            maxima[t] = max(maxima[t], len(points))
    return dict(bits=n, families=1 << size, qualifying_count_by_t=count[1:],
                largest_family_by_t=maxima[1:])

if __name__ == '__main__':
    print(json.dumps(dict(python=platform.python_version(),
          code_families=[test_all_families(m) for m in range(1,5)],
          ramsey_graphs=[test_graphs(4,3,3),test_graphs(7,3,4),test_graphs(7,4,3)]),
          indent=2,sort_keys=True))
