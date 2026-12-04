"""Verify the fixed-hole fractional cover and separate all induced odd cycles of length at least five."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json


def verify(record):
    D = int(record["denominator"])
    holes = set(map(tuple, record["holes"]))
    board = set(product(range(33), repeat=2))
    assert D > 0 and len(holes) == 14 and holes <= board
    assert all(r != 16 and c != 16 for r, c in holes)
    assert [sum((r > 16, c > 16) == q for r, c in holes) for q in product((False, True), repeat=2)] == [3, 4, 4, 3]
    weights = {}
    for r, c, a, b, numerator in record["half_turn_orbits"]:
        t = (r, c, a, b)
        mate = (30-r, 30-c, 2-a, 2-b)
        n = int(numerator)
        assert 0 <= r <= 30 and 0 <= c <= 30 and a in (0, 2) and b in (0, 2)
        assert 0 < n <= D and t < mate and t not in weights and mate not in weights
        weights[t] = weights[mate] = n
    tiles = sorted(weights)
    x = [weights[t] for t in tiles]
    buckets = defaultdict(list)
    for i, (r, c, a, b) in enumerate(tiles):
        cells = {(r+dr, c+dc) for dr, dc in product(range(3), repeat=2) if dr == a or dc == b}
        assert len(cells) == 5 and cells <= board
        for p in cells:
            buckets[p].append(i)
    assert all(sum(x[i] for i in buckets[p]) == (0 if p in holes else D) for p in board)
    assert sum(x) == 215*D
    adj = [set() for t in tiles]
    for ids in buckets.values():
        for i,j in combinations(ids, 2):
            adj[i].add(j)
            adj[j].add(i)
    # A violated odd cycle cannot contain a zero-weight vertex: after removing
    # such a vertex, the remaining vertices pair off along edges, each with sum <= D.
    # The edge slack D-x[u]-x[v] is nonnegative. Its sum on a (2k+1)-cycle
    # is (2k+1)D-2*sum(x), so exact violation is equivalent to total slack < D.
    ordered = [sorted(g, key=lambda j: (-x[j],j)) for g in adj]
    edge_count = sum(map(len,adj))//2
    assert all(x[i]+x[j] <= D for i,g in enumerate(adj) for j in g)
    prefixes = Counter()
    violations = Counter()
    triangles = Counter()
    examples = {}
    def visit(path, slack, forbidden):
        size = len(path)
        prefixes[size] += 1
        start, last = path[0], path[-1]
        for v in ordered[last]:
            next_slack = slack + D - x[last] - x[v]
            if next_slack >= D:
                break
            if v <= start or v in forbidden:
                continue
            if size > 1 and v in adj[start]:
                if size % 2 == 0 and path[1] < v and next_slack + D - x[v] - x[start] < D:
                    cycle = path + [v]
                    gap = sum(x[i] for i in cycle) - (len(cycle)//2)*D
                    assert gap > 0
                    if len(cycle) == 3:
                        triangles[3] += 1
                    else:
                        violations[len(cycle)] += 1
                        if len(cycle) not in examples or gap > examples[len(cycle)]["gap"]:
                            examples[len(cycle)] = {"gap":gap,"tiles":[tiles[i] for i in cycle]}
                # An edge to the first vertex would be a chord in any longer cycle.
                continue
            # All neighbors of an internal path vertex become forbidden once
            # it has both intended cycle neighbors. Exempt the start for closure.
            visit(path + [v], next_slack, forbidden | {last} | (adj[last] if size>1 else set()))
    for i in range(len(tiles)):
        visit([i],0,set())
    return {"support":len(tiles),"edge_count":edge_count,"prefixes":dict(prefixes),
            "violated_induced_odd_holes":dict(violations),"violated_triangles":triangles[3],
            "strongest_by_length":examples,"total_weight":215,"denominator":str(D)}


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--require-no-odd-holes", action="store_true")
    args = parser.parse_args()
    result = verify(json.loads(args.certificate.read_bytes()))
    print(json.dumps(result, sort_keys=True))
    if args.require_no_odd_holes and result["violated_induced_odd_holes"]:
        raise SystemExit("a violated odd-hole inequality exists")
