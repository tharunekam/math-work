"""Exact saturation and independent-set checks for the hub and matching construction."""
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from random import Random


def base_graph(name):
    if name == "C5":
        return 5, [(i, (i+1) % 5) for i in range(5)], [0, 1, 0, 1, 2]
    # In KG(5,2), adjacency is disjointness. The last color consists of
    # two-subsets of a three-element set, which are pairwise intersecting.
    labels = list(combinations(range(5), 2))
    edges = [(i, j) for i, j in combinations(range(10), 2)
             if set(labels[i]).isdisjoint(labels[j])]
    return 10, edges, [min(x[0], 2) for x in labels]


def add_edge(graph, u, v):
    assert u != v
    graph[u] |= 1 << v
    graph[v] |= 1 << u


def vertices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def make_graph(name, n):
    size, base_edges, colors = base_graph(name)
    assert all(colors[u] != colors[v] for u, v in base_edges)
    left = [size+2*i for i in range(n)]
    right = [x+1 for x in left]
    hubs = []
    for color in sorted(set(colors)):
        group = [i for i, c in enumerate(colors) if c == color]
        hubs.extend([group+left, group+right])
    for bit in range((n-1).bit_length()):
        for flip in (0, 1):
            hubs.append([right[i] if ((i >> bit) & 1) ^ flip else left[i] for i in range(n)])
    ordinary = size+2*n
    graph = [0]*(ordinary+len(hubs))
    for u, v in base_edges + list(zip(left, right)):
        add_edge(graph, u, v)
    for i, neighbors in enumerate(hubs, start=ordinary):
        for v in neighbors:
            add_edge(graph, i, v)
    return graph, size, ordinary


def all_pairs_have_edge_or_common_neighbor(graph, count):
    return all(graph[u] & ((1 << v) | graph[v]) for u, v in combinations(range(count), 2))


def triangle_free(graph):
    return all(not (graph[u] & graph[v]) for u in range(len(graph)) for v in vertices(graph[u]))


def saturate(initial, ordinary, order):
    graph = initial.copy()
    pairs = list(combinations(range(len(graph)), 2))
    if order == "reverse":
        pairs.reverse()
    elif isinstance(order, int):
        Random(order).shuffle(pairs)
    hub_ordinary = hub_hub = 0
    for u, v in pairs:
        if graph[u] & (1 << v) or graph[u] & graph[v]:
            continue
        assert v >= ordinary
        add_edge(graph, u, v)
        if u >= ordinary:
            hub_hub += 1
        else:
            hub_ordinary += 1
    return graph, hub_ordinary, hub_hub


def independent_counter(graph):
    @cache
    def count(mask):
        if not mask:
            return 1
        v = max(vertices(mask), key=lambda x: (graph[x] & mask).bit_count())
        without = mask ^ (1 << v)
        return count(without) + count(without & ~graph[v])
    return count


def audit(name, n, order):
    initial, size, ordinary = make_graph(name, n)
    order_name = f"seed-{order}" if isinstance(order, int) else order
    length = len(initial)
    h = length-ordinary
    base_mask = (1 << size)-1
    base = [initial[v] & base_mask for v in range(size)]
    assert triangle_free(base) and all_pairs_have_edge_or_common_neighbor(base, size)
    assert triangle_free(initial)
    assert all_pairs_have_edge_or_common_neighbor(initial, ordinary)
    graph, cross, inside = saturate(initial, ordinary, order)
    assert triangle_free(graph)
    assert all_pairs_have_edge_or_common_neighbor(graph, length)
    assert any(not (graph[u] & (1 << v)) for u, v in combinations(range(length), 2))
    nohub_mask = (1 << ordinary) - 1
    assert all((initial[u] & nohub_mask) == (graph[u] & nohub_mask) for u in range(ordinary))
    count = independent_counter(graph)
    base_count = count((1 << size)-1)
    nohub = count(nohub_mask)
    total = count((1 << length)-1)
    assert nohub == base_count * 3**n
    # Sum independently over the exact hub subset. Incompatible hub subsets
    # contribute zero, and each surviving subset has its own restricted ordinary graph.
    nonempty = possible = maximum = 0
    for subset in range(1, 1 << h):
        hub_mask = subset << ordinary
        ns = 0
        for v in vertices(hub_mask):
            ns |= graph[v]
        if ns & hub_mask:
            continue
        allowed = nohub_mask & ~ns
        per_subset = count(allowed)
        assert per_subset <= base_count * 2**n
        possible += 1
        nonempty += per_subset
        maximum = max(maximum, per_subset)
    bound = ((1 << h)-1) * base_count * 2**n
    assert nohub + nonempty == total
    assert nonempty <= bound
    return dict(base=name, pairs=n, order=order_name, vertices=length, hubs=h, base_sets=base_count,
                added_hub_ordinary_edges=cross, added_hub_hub_edges=inside, diameter=2,
                independent_sets=total, no_hub=nohub, any_hub=nonempty, any_hub_bound=bound,
                independent_nonempty_hub_subsets=possible, largest_exact_hub_subset_fiber=maximum)


if __name__ == "__main__":
    rows = [audit(name, n, order) for name in ("C5", "Petersen") for n in range(2, 7)
            for order in ("lex", "reverse", 17, 137)]
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps({"trials": len(rows), "results": rows}, indent=2)+"\n")
    print(f"Passed {len(rows)} exact checks")
