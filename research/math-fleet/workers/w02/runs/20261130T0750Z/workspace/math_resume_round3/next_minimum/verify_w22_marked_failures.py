"""Small exhaustive-domain checks for the one supplied coloring of W22."""
import json
from collections import Counter
from color_w22_pentagons import CERTIFICATES, instance, target


def refute(graph, base):
    n, edges, marked = graph
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    branch_nodes = 0
    leaves = 0
    singles = 0
    def check(partial):
        nonlocal branch_nodes, leaves, singles
        while len(partial) < n:
            lists = {v: set(range(5)) - {partial[w] for w in neighbors[v] if w in partial}
                     for v in range(n) if v not in partial}
            v = min(lists, key=lambda w: (len(lists[w]), w))
            options = sorted(lists[v])
            if not options:
                leaves += 1
                return True
            if len(options) > 1:
                branch_nodes += 1
                assert branch_nodes <= 1000
                return all(check(partial | {v: a}) for a in options)
            singles += 1
            partial[v] = options[0]
        return False
    valid_refutation = check(dict(zip(marked, base)))
    return valid_refutation, branch_nodes, leaves, singles


def run():
    adjacency, base, _ = instance()
    report = json.loads(CERTIFICATES.read_text())
    counts = Counter()
    branch_cases = []
    for record in report["cycles"]:
        if record["marked_status"] == 1:
            continue
        impossible, branches, leaves, singles = refute(target(adjacency,record["cycle"]),base)
        assert impossible
        if branches:
            counts["branching"] += 1
            branch_cases.append({"cycle":record["cycle"],"branch_points":branches,
                                 "empty_domain_leaves":leaves})
        elif singles:
            counts["unit_propagation"] += 1
        else:
            counts["immediate_empty_domain"] += 1
    assert sum(counts.values()) == 333
    print(json.dumps({"nonextendible_prescribed_colorings":sum(counts.values()),
                      "refutation_types":counts,"branching_cases":branch_cases},indent=2))


if __name__ == "__main__":
    run()
