"""Replay mark-reversing subgraph certificates and every reachable source dependency."""
from hashlib import sha256
import json
from pathlib import Path
import sys

from geodesic_surplus import packed_rows


def replay(worker, plan_file="checker/distance-six-reversed-copies.json"):
    plan = json.loads((worker / plan_file).read_bytes())
    raw = (worker / "corrected-packet" / plan["target"]).read_bytes()
    if sha256(raw).hexdigest() != plan["sha256"]:
        raise ValueError("the registered source changed")
    rows = packed_rows(raw.decode("utf-8"))
    witnesses = {}
    for item in plan["witnesses"]:
        index, target, image = item["row"], item["target"], item["names"]
        if not 0 <= target < index < len(rows) or index in witnesses:
            raise ValueError("invalid or duplicate reverse-copy dependency")
        host_order, host_edges = rows[index][:2]
        child_order, child_edges = rows[target][:2]
        if (len(image) != child_order or len(set(image)) != len(image) or image[:2] != [1, 0]
                or not all(0 <= v < host_order for v in image)):
            raise ValueError("invalid marked vertex injection")
        known = {tuple(sorted(e)) for e in host_edges}
        if not all(tuple(sorted((image[a], image[b]))) in known for a, b in child_edges):
            raise ValueError("an embedded earlier pattern has a missing edge")
        witnesses[index] = target

    def visit(use_copies):
        direct, aliases, pending = set(), set(), [len(rows) - 1]
        extensions = references = 0
        while pending:
            i = pending.pop()
            if i in direct or i in aliases:
                continue
            if use_copies and i in witnesses:
                aliases.add(i)
                pending.append(witnesses[i])
                continue
            direct.add(i)
            n, _, pivot, seen, outcomes = rows[i]
            for j in range(n + (n < 21)):
                if j == pivot or j in seen:
                    continue
                extensions += 1
                child = outcomes[j]
                if child is None:
                    continue
                if type(child) is not int or not 0 <= child < i:
                    raise ValueError("invalid original child")
                references += 1
                pending.append(child)
        return direct, aliases, extensions, references

    original, _, before, refs = visit(False)
    direct, aliases, after, remaining = visit(True)
    live = set().union(*(range(a, b + 1) for a, b in plan["live_ranges"]))
    if ((len(original), before, refs) != (plan["source_rows"], plan["source_extensions"], plan["original_references"])
            or (len(direct), len(aliases), after, remaining) != (plan["ordinary_rows"], plan["reversed_copies"],
                                                               plan["remaining_extensions"], plan["remaining_references"])
            or aliases != set(witnesses) or live != direct | aliases):
        raise ValueError("the complete reachable proof graph differs")
    return {"original_rows": len(original), "original_extensions": before, "original_references": refs,
            "ordinary_rows": len(direct), "reversed_copies": len(aliases), "extensions": after,
            "references": remaining, "source_sha256": plan["sha256"]}


if __name__ == "__main__":
    worker = Path(sys.argv[1]).resolve()
    if len(sys.argv) == 2:
        print(json.dumps(replay(worker), indent=2))
    else:
        print(json.dumps({plan: replay(worker, plan) for plan in sys.argv[2:]}, indent=2))
