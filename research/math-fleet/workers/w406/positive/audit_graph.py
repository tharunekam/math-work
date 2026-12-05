"""Audit the full interface between the 47 positive tree and the zero subtrees."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from catalogue import CATALOGUE, GZIP_BLOB, RUN, W114, checked_bytes

ZERO = RUN / "hosted-evidence/47-boundaries/zero-roots.jsonl.gz"
ZERO_BLOB = "350c28f5c300e217bc5a2e1af6e0a35f9ad192ca"

def key(s):
    return int(s["level"]), int(s["b"]), int(s.get("c", 0)), str(int(s["D"])), tuple(s["X"])

def digest(edges):
    sha = hashlib.sha256()
    for row in sorted(edges, key=lambda edge: (edge[0], edge[1])):
        sha.update((json.dumps(row, separators=(",", ":")) + "\n").encode())
    return sha.hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def records(checkout, path, expected):
    raw = checked_bytes(checkout / path, expected)
    return [json.loads(line) for line in gzip.decompress(raw).splitlines()]

def audit(checkout):
    positive = records(checkout, CATALOGUE, GZIP_BLOB)
    zero = records(checkout, ZERO, ZERO_BLOB)
    pos_index = {key(r["state"]): (index, r) for index, r in enumerate(positive)}
    zero_index = {key(r["state"]): r for r in zero}
    require(len(pos_index) == len(positive) == 3972, "positive inventory size or repeated state")
    require(len(zero_index) == len(zero) == 4958, "zero inventory size or repeated state")
    require(not pos_index.keys() & zero_index.keys(), "overlapping positive and zero states")
    incoming_pos = set()
    incoming_zero = set()
    pos_edges = []
    zero_edges = []
    expected_root = (45, 47, 1, "268435456", (13, 19, 31, 43, 47))
    for index, r in enumerate(positive):
        state = key(r["state"])
        require(state[2] == 1, "unexpected number of threes")
        before = int(r["preorder"])
        next_preorder = before + 1
        next_cursor = r["after_self"]
        witness = r["witness"]
        for child_index, item in enumerate(witness["children"]):
            child = key(item)
            require(child[0] + 1 == state[0], "level mismatch")
            if child[2] == 1:
                child_position, target = pos_index[child]
                require(child_position < index, "positive certificate is not in postorder")
                visited, edges = incoming_pos, pos_edges
            else:
                require(child[2] == 0, "invalid child count of threes")
                target = zero_index[child]
                visited, edges = incoming_zero, zero_edges
            require(child not in visited, "duplicate incoming edge")
            visited.add(child)
            parent_z = int(witness["z"])
            require(int(target["parentZ"]) == parent_z, "different inherited cutoff")
            require(int(target["preorder"]) == next_preorder, "subtree gap or overlap")
            require(target["begin"] == next_cursor, "subtree input cursor mismatch")
            require(int(target["rows"]) > 0, "empty subtree")
            next_preorder += int(target["rows"])
            next_cursor = target["end"]
            edges.append([before, child_index, parent_z, child])
        require(next_preorder == before + int(r["rows"]), "subtree does not exhaust parent rows")
        require(next_cursor == r["end"], "subtree output cursor mismatch")
    require(pos_index.keys() - incoming_pos == {expected_root}, "unexpected positive root")
    require(zero_index.keys() == incoming_zero, "missing or extraneous zero root")
    root = pos_index[expected_root][1]
    zero_nodes = sum(int(r["rows"]) for r in zero)
    require(int(root["preorder"]) == 0 and root["parentZ"] is None, "wrong root origin")
    require(int(root["rows"]) == len(positive) + zero_nodes == 369516, "full row count differs")
    return {"w114_commit": W114, "positive_blob": GZIP_BLOB, "zero_blob": ZERO_BLOB,
            "root": expected_root, "root_before": root["begin"], "root_after": root["end"],
            "total_rows": 369516, "positive_rows": len(positive), "inside_zero_subtrees": zero_nodes,
            "positive_terminal": sum(r["witness"].get("terminal", False) for r in positive),
            "positive_edges": len(pos_edges), "zero_edges": len(zero_edges),
            "matched_child_input_cursors": len(pos_edges) + len(zero_edges),
            "matched_parent_output_cursors": len(positive),
            "positive_edges_sha256": digest(pos_edges), "zero_edges_sha256": digest(zero_edges)}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path, help="checkout containing the immutable W114 evidence")
    print(json.dumps(audit(parser.parse_args().evidence), indent=2))
