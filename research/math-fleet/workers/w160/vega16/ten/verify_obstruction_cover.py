"""Verify the exact minimum number of original region additions needed for the 100 witness points."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
read = lambda n: json.loads((HERE/n).read_bytes())


def main():
    cert = read("witness-cover-minimum.json")
    known = read("complement-symmetry-906-receipt.json")
    witnesses = read("complement-symmetry-906.json")["strict_witnesses"]
    unknown = known["remaining_ids"]
    poly = read("polytope.json")["vertices"]
    cells = read("triangulation.json")["simplices"]
    facets = read("simplex-facet-forms.json")
    perm = read("symmetry-cover.json")["automorphisms"]
    all_sets = set()
    for key, w in witnesses.items():
        x = [sum(a*poly[v][j] for a,v in zip(w["weights"], cells[int(key)], strict=True)) for j in range(10)]
        for g, expected in zip(perm, w["roots"], strict=True):
            y = [x[j] for j in g]
            contains = [i for i in unknown if all(sum(a*b for a,b in zip(row,y,strict=True)) >= 0 for row in facets[i])]
            assert contains == [expected]
        all_sets.add(tuple(sorted(set(w["roots"]))))
    edges = [frozenset(e) for e in cert["irredundant"]]
    core = {frozenset(e) for e in all_sets}
    assert set(edges) == {e for e in core if not any(s < e for s in core)}
    choices = set(cert["choice"])
    assert choices <= set(unknown) and len(choices) == cert["minimum"] == 22
    assert all(choices.intersection(e) for e in all_sets)
    branches = leaves = 0

    def exclude(node, left, budget):
        nonlocal branches, leaves
        if "packing" in node:
            pack = node["packing"]
            assert len(pack) > budget and set(pack) <= left
            flattened = [v for i in pack for v in edges[i]]
            assert len(flattened) == len(set(flattened))
            leaves += 1
            return
        i = node["edge"]
        assert i in left and set(map(int, node["children"])) == edges[i]
        branches += 1
        for v in edges[i]:
            exclude(node["children"][str(v)], {j for j in left if v not in edges[j]}, budget - 1)

    assert cert["lower_budget"] == 21
    exclude(cert["branch_tree"], set(range(len(edges))), 21)
    assert (branches, leaves) == (cert["branch_nodes"], cert["packing_leaves"])
    print(json.dumps(dict(witness_points=len(witnesses), obligations=len(all_sets),
                          irredundant=len(edges), minimum=22, branches=branches, leaves=leaves)))


if __name__ == "__main__":
    main()
