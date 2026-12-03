"""Replay two fixed inputs and the explicit double-Mycielski embedding, using stdlib."""
from itertools import combinations
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
W22 = BASE.parents[1] / "math_resume_erdos1013/remaining_core/next_step/witness_22.json"
D0 = (0, 1, 2, 3, 4)
OBSTRUCTIONS = {(0, 2), (1, 1), (1, 2)}


def graph(n, edges):
    out = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n and v not in out[u]
        out[u].add(v)
        out[v].add(u)
    return out


def edge_count(g):
    return sum(map(len, g)) // 2


def proper(g, colors, vertices, palette):
    assert all(colors[u] in palette for u in vertices)
    assert all(colors[u] != colors[v] for u in vertices for v in g[u] & vertices)


def triangle_free(g):
    assert all(not (g[u] & g[v]) for u in range(len(g)) for v in g[u])


def patterns(g, order, k):
    """All color partitions. A new label is always the least unused nonnegative integer."""
    colors = {}
    def visit(i, used):
        if i == len(order):
            yield colors.copy()
            return
        u = order[i]
        for a in range(min(k, used+1)):
            if all(colors[v] != a for v in g[u] & colors.keys()):
                colors[u] = a
                yield from visit(i+1, max(used, a+1))
                del colors[u]
    yield from visit(0, 0)


def compression(g, d):
    ds = set(d)
    def orbit(amount):
        if amount == 0:
            return [()]
        if amount == 1:
            return [(x,) for x in d]
        assert amount == 2
        return [tuple(sorted((d[i-1], d[(i+1) % 5]))) for i in range(5)]
    states = [(v, ()) for v in d]
    for v in sorted(set(range(len(g))) - ds):
        states.extend((v, j) for j in orbit(len(g[v] & ds)))
    edges = []
    for i, j in combinations(range(len(states)), 2):
        u, left = states[i]
        v, right = states[j]
        if u in ds and v in ds:
            on = v in g[u]
        elif u in ds:
            on = u in right
        elif v in ds:
            on = v in left
        else:
            on = v in g[u] and not set(left).intersection(right)
        if on:
            edges.append((i,j))
    return states, graph(len(states), edges)


def mycielski(g):
    n = len(g)
    edges = {(u,v) for u in range(n) for v in g[u] if u < v}
    edges.update((u,n+v) for u in range(n) for v in g[u])
    edges.update((n+v,2*n) for v in range(n))
    return graph(2*n+1,sorted(edges))


def lowered_coloring(states, d, colors):
    """Use a three-color outside coloring and two fresh colors."""
    mobile = dict(zip(d, (0,3,0,3,4)))
    return [
        mobile[v] if v in mobile else
        colors[v] if colors[v] else
        min({0,3,4} - {mobile[x] for x in j})
        for v,j in states
    ]


def critical_case():
    data = json.loads((BASE/"critical_witness_planted.json").read_text())
    g = graph(data["n"],data["edges"])
    triangle_free(g)
    all_v = set(range(len(g)))
    deletions = data["delete_vertex_3colorings"]
    assert len(deletions) == len(g)
    for u, c in enumerate(deletions):
        assert c[u] == -1
        proper(g,c,all_v-{u},range(3))
    assert sum(1 for _ in patterns(g,range(11),3)) == 29
    assert sum(1 for _ in patterns(g,range(len(g)),3)) == 0
    seed = [g[i] & set(range(11)) for i in range(11)]
    proper(seed,[0,1,0,2,1,0,1,0,1,1,2],set(range(11)),range(3))
    states, h = compression(g,D0)
    triangle_free(h)
    pair = [(tuple(sorted(((i-1)%5,(i+1)%5)))) for i in D0]
    keyed = [(i,()) for i in D0]
    keyed += [(5,j) for j in pair] + [(8,())]
    keyed += [(6,j) for j in pair] + [(7,j) for j in pair] + [(9,()),(10,())]
    double = mycielski(mycielski(graph(5,[(0,1),(0,4),(1,2),(2,3),(3,4)])))
    embedding = [states.index(k) for k in keyed]
    assert len(set(embedding)) == len(double)
    assert all((v in double[u]) == (embedding[v] in h[embedding[u]])
               for u,v in combinations(range(len(double)),2))
    proper(h,lowered_coloring(states,D0,deletions[0]),set(range(len(h))),range(5))
    return {"base_order":len(g), "base_edges":edge_count(g), "base_3color_patterns":0,
            "seed_3color_patterns":29, "vertex_deletion_certificates":len(deletions),
            "compressed_order":len(h), "compressed_edges":edge_count(h),
            "double_mycielski_order":len(double), "double_mycielski_edges":edge_count(double),
            "double_mycielski_embedding_checked_pairs":len(double)*(len(double)-1)//2,
            "compressed_5coloring_checked":True}


def w22_case():
    data = json.loads(W22.read_text())
    g = graph(data["vertices"],data["edges"])
    d = (5,10,19,21,12)
    ds = set(d)
    outside = sorted(set(range(len(g)))-ds)
    colors = dict(zip(outside,[0,1,0,1,2,1,0,1,2,2,2,1,3,0,0,1,1],strict=True))
    proper(g,colors,set(outside),range(4))
    assert sum(1 for _ in patterns(g,outside,3)) == 0
    bad = [(u,v) for u,v in combinations(outside,2) if v in g[u] and
           tuple(sorted((len(g[u]&ds),len(g[v]&ds)))) in OBSTRUCTIONS]
    assert not any({colors[u],colors[v]} == {0,3} for u,v in bad)
    states,h = compression(g,d)
    triangle_free(h)
    mobile = dict(zip(d,(0,3,0,3,4)))
    centre = {tuple(sorted((d[i-1],d[(i+1)%5]))):d[i] for i in range(5)}
    result = []
    for v,j in states:
        if v in ds:
            a = mobile[v]
        elif colors[v] in {1,2} or not j:
            a = colors[v]
        elif len(j)==2:
            a = mobile[centre[j]]
        else:
            a = min({0,3,4}-{mobile[j[0]],3-colors[v]})
        result.append(a)
    proper(h,result,set(range(len(h))),range(5))
    return {"cycle":d, "remainder_3color_patterns":0, "remainder_4coloring":colors,
            "outside_obstructing_edges":len(bad), "missing_color_pair":[0,3],
            "compressed_order":len(h), "compressed_edges":edge_count(h),
            "compressed_5coloring_checked":True}


if __name__=="__main__":
    print(json.dumps({"critical":critical_case(),"w22":w22_case()},indent=2))
