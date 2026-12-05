"""Replay quotientOK from the row literals in a generated Lean file."""

import argparse
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

from audit_cover import check, edge, witness


def verify(path, *, triangle_root=False):
    raw = path.read_bytes()
    source = raw.decode()
    matches = re.findall(r"^private def cardRow(\d+) : QuotientRow :=\n  ⟨([^\n]*)⟩$", source, re.M)
    rows = [literal_eval("(" + text + ")") for _, text in matches]
    which = lambda values: list(map(int, values))
    check(which(i for i, _ in matches) == list(range(len(rows))), "incomplete row declarations")
    database = re.search(r"private def representatives : Array QuotientRow := #\[([^\]]+)\]", source).group(1)
    check(which(re.findall(r"cardRow(\d+)", database)) == list(range(len(rows))), "row array permutation")
    checks = re.findall(r"private theorem checkedRow(\d+) : quotientOK representative (\d+) = true := by decide \+kernel", source)
    check(len(checks) == len(rows) and all(int(i) == int(idx) == j for j, (i, idx) in enumerate(checks)),
          "missing reflected row proof")
    checked = which(re.findall(r"^  · exact checkedRow(\d+)$", source, re.M))
    check(checked == list(range(len(rows))), "incorrect proof enumeration")
    entry = "quotient_from_triangle G regular upper square eight" if triangle_root else "completeOfQuotient"
    entry = re.escape(entry) + r" representative (\d+) (\d+) \(by decide\) rfl rfl checkedRows"
    count, root = map(int, re.search(entry, source).groups())
    triangle_edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8)]
    expected_root = (9, triangle_edges) if triangle_root else (1, [])
    check(count == len(rows) and rows[root][0:2] == expected_root, "incorrect root")
    counts = Counter()
    depths = []
    children = {}
    for idx, (order, listed, pivot, denials, table) in enumerate(rows):
        check(0 <= pivot < order <= 20, "invalid state")
        edges = set(map(lambda e: edge(*e), listed))
        check(len(edges) == len(listed) and all(0 <= a < b < order for a, b in edges),
              "invalid representative edges")
        adjacency = [{b for b in range(order) if edge(a, b) in edges} for a in range(order)]
        known = adjacency[pivot]
        blocked = {witness(w, order, edges, pivot) for w in denials}
        check(len(blocked) == len(denials), "repeated blocker")
        allowed = {j for j in range(order) if j != pivot and j not in blocked and
                   (j in known or len(adjacency[j]) != 4)}
        extras = allowed - known
        counts["maximum_allowed_extra_vertices"] = max(counts["maximum_allowed_extra_vertices"], len(extras))
        counts["power_set_rows_before_card_filter"] += 1 << len(extras)
        counts["checked_denials"] += len(denials)
        expected = set()
        for size in range(5 - len(known)):
            for chosen in combinations(extras, size):
                b = known | set(chosen)
                if order + 4 - len(b) <= 20:
                    expected.add(sum(1 << j for j in b))
        actual = {m for m, _, _ in table}
        check(expected == actual and len(actual) == len(table), f"choice set at representative {idx}")
        counts["empty_choice_sets"] += not actual
        children[idx] = set()
        for m, action, code in table:
            b = {j for j in range(order) if m & (1 << j)}
            size = order + 4 - len(b)
            extended = edges | {edge(pivot, j) for j in b | set(range(order, size))}
            if action % 2:
                word = action // 2
                end = witness(word, size, extended, pivot)
                check(edge(pivot, end) in extended, "missing natural closing edge")
                counts["closed_cycle_witnesses"] += 1
            else:
                child = action // 2
                check(0 <= child < idx, "non-decreasing proof induction")
                child_order, child_edges = rows[child][:2]
                names = list(range(child_order)) if code == 0 else [(code >> (5*j)) % 32 for j in range(child_order)]
                check(len(set(names)) == child_order and all(0 <= j < size for j in names), "noninjective relabeling")
                check(all(0 <= a < child_order and 0 <= b < child_order and edge(names[a], names[b]) in extended
                          for a, b in child_edges), "representative edge absent from extension")
                counts["recursive_embeddings"] += 1
                counts["nonidentity_embeddings"] += code != 0
                children[idx].add(child)
        depths.append(1 + max((depths[ch] for ch in children[idx]), default=0))
    reachable = set()
    todo = [root]
    while todo:
        i = todo.pop()
        if i not in reachable:
            reachable.add(i)
            todo.extend(children[i])
    check(reachable == set(range(len(rows))), "unreachable representative")
    return {"source_sha256": sha256(raw).hexdigest(), "source_bytes": len(raw), "root": root,
            "rows": len(rows), "maximum_dependency_depth": depths[root], **counts,
            "lean_kernel_checked": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--triangle-root", action="store_true")
    args = parser.parse_args()
    result = verify(args.source, triangle_root=args.triangle_root)
    print(json.dumps(result, sort_keys=True))
    if args.receipt:
        args.receipt.write_text(json.dumps(result, indent=2) + "\n")
