"""Independent integer checks of the mixed four-cube local classification.

Uses explicit sets of retained cube edges and brute-force top-layer choices,
rather than the symbolic equations used by MixedFourCube.lean.
"""
import hashlib
import itertools
import json
from pathlib import Path


def root_and_third_layer(root_arcs, tags):
    """Root-open axes 0,1,2, closed axis3; all initial two-step losses zero."""
    open_after_first = {i: [j for j in range(4) if j == 3 or (i, j) in root_arcs]
                        for i in range(3)}
    tag_indices = [(i, a, b) for i in range(3)
                   for a, b in itertools.combinations(open_after_first[i], 2)]
    local_arcs = {(i, a, b) if tag else (i, b, a)
                  for (i, a, b), tag in zip(tag_indices, tags)}
    edges = {(0, i) for i in range(3)}
    edges.update((1 << i, j) for i, directions in open_after_first.items()
                 for j in directions)
    for a, b in itertools.combinations(range(4), 2):
        i, j = (b, a) if b < 3 and (b, a) in root_arcs else (a, b)
        s = (1 << a) | (1 << b)
        for k in range(4):
            if k in (a, b):
                continue
            if k not in open_after_first[i] or (i, j, k) in local_arcs:
                edges.add((s, k))
    return tag_indices, edges


def check_top(edges, top):
    edges = edges | {(15 ^ (1 << i), i) for i, bit in enumerate(top) if bit}
    defects = []
    for s in range(16):
        for i, j in itertools.combinations([i for i in range(4) if not s & (1 << i)], 2):
            first_i, first_j = (s, i) in edges, (s, j) in edges
            path_i = first_i and (s | (1 << i), j) in edges
            path_j = first_j and (s | (1 << j), i) in edges
            if path_i and path_j:
                return None
            if first_i or first_j:
                if not (path_i or path_j):
                    defects.append((s, i, j))
    return defects


def main():
    results = []
    for name, root_arcs in [
        ("transitive", {(0, 1), (0, 2), (1, 2)}),
        ("cyclic", {(0, 1), (1, 2), (2, 0)}),
    ]:
        tag_indices, _ = root_and_third_layer(root_arcs, ())
        accepted = []
        minima = []
        for tags in itertools.product((0, 1), repeat=len(tag_indices)):
            _, edges = root_and_third_layer(root_arcs, tags)
            minimum = 7
            good_tops = []
            for top in itertools.product((0, 1), repeat=4):
                defects = check_top(edges, top)
                if defects is None:
                    continue
                # A source of rank >=3 cannot support a two-step face.
                # The closed singleton3 may have a defect, but is unreachable;
                # its outgoing edges were set to zero by this construction.
                assert all(s.bit_count() == 2 for s, _, _ in defects)
                minimum = min(minimum, len(defects))
                if not defects:
                    good_tops.append(top)
                    accepted.append({"tags": tags, "top_bits": top})
            minima.append({"tags": tags, "minimum_defects_at_rank_2": minimum})
            if name == "transitive":
                h, x, y, z = tags
                assert bool(good_tops) == (x == 1-h and y == h)
                if good_tops:
                    assert good_tops == [(0, 1, 1, 1)]
            else:
                assert bool(good_tops) == (tags == (1, 1, 1))
                if good_tops:
                    assert good_tops == [(1, 1, 1, 0)]
        results.append({"root_tournament": name,
                        "tag_indices": tag_indices,
                        "tag_top_configurations_checked": 2 ** (len(tag_indices) + 4),
                        "zero_loss_configurations": accepted,
                        "minimum_defect_table": minima})
    return {"formal_verification": False,
            "method": "explicit retained edge sets, all faces, all terminal-edge choices",
            "results": results,
            "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


if __name__ == "__main__":
    result = main()
    Path(__file__).with_name("mixed-four-cube-checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"configurations_checked": sum(r["tag_top_configurations_checked"]
                                                     for r in result["results"]),
                      "transitive_zero_loss_cases": len(result["results"][0]["zero_loss_configurations"]),
                      "cyclic_zero_loss_cases": len(result["results"][1]["zero_loss_configurations"]),
                      "formal_verification": False,
                      "script_sha256": result["script_sha256"]}, indent=2))
