"""Replay nine continuum transfers and all 100 obstruction witnesses with integers."""
import json
from pathlib import Path

import clip

HERE = Path(__file__).resolve().parent
read = lambda name: json.loads((HERE / name).read_bytes())


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def main():
    poly = read("polytope.json")
    vertices = poly["vertices"]
    cells = read("triangulation.json")["simplices"]
    prior = set(read("coverage-897.json")["completed_ids"])
    unknown = sorted(set(range(len(cells))) - prior)
    certificate = read("complement-symmetry-906.json")
    actions = read("symmetry-cover.json")["automorphisms"]
    facets = read("simplex-facet-forms.json")
    edges = {tuple(sorted(e)) for g in poly["graphs"] if g["key"] == poly["target"] for e in g["edges"]}
    assert len(prior) == 897 and len(unknown) == 109 and len(cells) == len(facets) == 1006
    assert len(vertices) == 78 and all(len(v) == 10 and sum(v) == 60 for v in vertices)
    points = clip.exact_poly(poly["constraints"], 10)
    assert all(60 % sum(p) == 0 for p in points)
    assert sorted(tuple(v*(60//sum(p)) for v in p) for p in points) == list(map(tuple, vertices))
    assert clip.triang(poly["constraints"], vertices) == list(map(tuple, cells))
    for cid, cell in enumerate(cells):
        forms = facets[cid]
        assert len(cell) == len(forms) == 10 and all(len(row) == 10 for row in forms)
        for i, row in enumerate(forms):
            products = [dot(row, vertices[v]) for v in cell]
            assert products[i] > 0 and all(n == 0 for j, n in enumerate(products) if j != i)
    group = set(map(tuple, actions))
    assert len(group) == 4 and all(tuple(p[q[i]] for i in range(10)) in group for p in actions for q in actions)
    all_vertices = set(map(tuple, vertices))
    for g in actions:
        assert sorted(g) == list(range(10)) and all(g[g[j]] == j for j in range(10))
        assert {tuple(sorted((g[a], g[b]))) for a, b in edges} == edges
        assert {tuple(v[j] for j in g) for v in vertices} == all_vertices

    proven, found, counts = set(), set(), {"simple": 0, "farkas": 0}
    for proof in certificate["proved"]:
        root, order = proof["root"], proof["actions"]
        assert root in unknown and root not in proven and sorted(order) == [1, 2, 3]
        proven.add(root)
        endpoints = [vertices[v] for v in cells[root]]
        table = {g: {cid: [[dot(row, [v[j] for j in actions[g]]) for v in endpoints]
                           for row in facets[cid]] for cid in unknown} for g in order}
        consumed = set()

        def exclude(depth, path, inherited):
            assert depth < len(order), "unexcluded strictly interior combination"
            for cid in unknown:
                rows = inherited + table[order[depth]][cid]
                if any(max(row) <= 0 for row in rows):
                    counts["simple"] += 1
                    continue
                child = (*path, cid)
                key = ",".join(map(str, child))
                if key not in proof["rays"]:
                    exclude(depth + 1, child, rows)
                    continue
                ray = [(i, int(n)) for i, n in proof["rays"][key]]
                assert ray and all(0 <= i < len(rows) and n > 0 for i, n in ray)
                assert all(sum(n*rows[i][j] for i, n in ray) <= 0 for j in range(10))
                consumed.add(key)
                counts["farkas"] += 1

        exclude(0, (), [])
        assert consumed == set(proof["rays"])
    exterior_comparisons = 0
    for key, witness in certificate["strict_witnesses"].items():
        root = int(key)
        weights = witness["weights"]
        assert root in unknown and root not in proven and root not in found
        assert len(weights) == 10 and min(weights) > 0 and all(type(i) is int for i in weights)
        found.add(root)
        x = [sum(n * vertices[cells[root][i]][j] for i, n in enumerate(weights)) for j in range(10)]
        assert len(witness["roots"]) == len(actions) and witness["roots"][0] == root
        for g, cid in zip(actions, witness["roots"], strict=True):
            y = [x[j] for j in g]
            assert cid in unknown and all(dot(row, y) > 0 for row in facets[cid])
            assert all(any(dot(row, y) < 0 for row in facets[base]) for base in prior)
            exterior_comparisons += len(prior)
    assert len(proven) == 9 and len(found) == 100 and proven | found == set(unknown)
    print(json.dumps(dict(previous=len(prior), new=sorted(proven), complete=len(prior | proven),
                          strict_witnesses=len(found), exterior_comparisons=exterior_comparisons, **counts)))


if __name__ == "__main__":
    main()
