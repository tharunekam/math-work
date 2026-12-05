"""Replay the entire certificate against the finite sets in Cover.lean and Transition.lean."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def edge(a, b):
    return tuple(sorted((a, b)))


def unpack(word):
    length = 8 if word & (1 << 40) else 4
    vertices = [(word >> (5 * i)) & 31 for i in range(length)]
    expected = sum(v << (5 * i) for i, v in enumerate(vertices))
    if length == 8:
        expected += 1 << 40
    check(expected == word, "noncanonical path encoding")
    return vertices


def witness(word, order, edges, pivot):
    path = unpack(word)
    check(path[0] == pivot, "witness starts at a different pivot")
    check(all(0 <= a < order for a in path), "witness uses an undiscovered vertex")
    check(len(set(path)) == len(path), "witness repeats a vertex")
    check(all(edge(a, b) in edges for a, b in zip(path, path[1:])), "missing witness edge")
    return path[-1]


def audit(data):
    pending = [(0, 1, frozenset())]
    seen = set()
    counts = Counter()
    while pending:
        index, order, edges = pending.pop()
        check(0 <= index < len(data), "child index outside certificate")
        check(index not in seen, "unexpected sharing or repeated child index")
        seen.add(index)
        pivot, blockers, table = data[index]
        check(0 <= pivot < order <= 20, "invalid vertex bound or pivot")
        adjacency = [{b for b in range(order) if edge(a, b) in edges} for a in range(order)]
        check(all(a not in adj and len(adj) <= 4 for a, adj in enumerate(adjacency)),
              "invalid simple graph or degree bound")
        blocked = {witness(word, order, edges, pivot) for word in blockers}
        check(len(blocked) == len(blockers), "duplicate blocker")
        known = adjacency[pivot]
        allowed = {j for j in range(order) if j != pivot and j not in blocked
                   and (j in known or len(adjacency[j]) != 4)}
        extras = allowed - known
        counts["maximum_allowed_extra_vertices"] = max(counts["maximum_allowed_extra_vertices"], len(extras))
        counts["power_set_rows_before_card_filter"] += 1 << len(extras)
        expected = set()
        for count in range(5 - len(known)):
            for subset in combinations(extras, count):
                neighbors = known | set(subset)
                if order + 4 - len(neighbors) <= 20:
                    expected.add(sum(1 << j for j in neighbors))
        codes = dict(table)
        check(len(codes) == len(table), "duplicate branch mask")
        check(codes.keys() == expected, f"incomplete or extraneous cover at node {index}")
        counts["checked_nodes"] += 1
        counts["checked_blockers"] += len(blockers)
        counts["empty_choice_sets"] += not expected
        for mask, code in table:
            neighbors = [j for j in range(order) if mask & (1 << j)]
            new_order = order + 4 - len(neighbors)
            extended = edges | {edge(pivot, j) for j in neighbors}
            extended |= {edge(pivot, j) for j in range(order, new_order)}
            counts["checked_choices"] += 1
            if code % 2:
                endpoint = witness(code // 2, new_order, extended, pivot)
                check(edge(pivot, endpoint) in extended, "path does not close to a cycle")
                counts["closed_cycle_witnesses"] += 1
            else:
                check(code // 2 > index, "non-decreasing recursion certificate")
                pending.append((code // 2, new_order, extended))
                counts["recursive_choices"] += 1
    check(seen == set(range(len(data))), "unreachable node")
    return dict(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    result = {"sha256": sha256(raw).hexdigest(), "bytes": len(raw), **audit(json.loads(raw)),
              "lean_kernel_checked": False}
    print(json.dumps(result, sort_keys=True))
    if args.receipt:
        args.receipt.write_text(json.dumps(result, indent=2) + "\n")
