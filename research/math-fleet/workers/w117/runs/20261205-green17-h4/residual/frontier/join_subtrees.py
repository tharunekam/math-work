"""Compose sibling RUP certificates into a certificate on their common original guard."""
import argparse
import gzip
import hashlib
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root), str(root / "motifs")]
from discharge import unit_chain
from residual_rup import read_inputs, replay


def discharge_child(original, guard, decision, child, database, result):
    """Discharge a single decision, retaining original IDs and all parent assumptions."""
    if child["cube"] != [decision, *guard] or child["original_clauses"] != len(original):
        raise ValueError("child does not extend the exact parent")
    steps = child["steps"]
    replay(original, child["cube"], steps)
    size = len(original)
    old_cut = size + 1 + len(guard)
    mapped = {}
    for old_id, (clause, hints) in enumerate(steps, old_cut + 1):
        lifted = list(dict.fromkeys([-decision, *clause]))
        if any(-lit in lifted for lit in lifted):
            continue
        ids = []
        for hint in hints:
            if hint <= size:
                ids.append(hint)
            elif size + 1 < hint <= old_cut:
                ids.append(hint - 1)
            elif hint > old_cut and hint in mapped:
                ids.append(mapped[hint])
        clean = unit_chain(database, lifted, ids, True)
        result.append([lifted, clean])
        database.append(lifted)
        mapped[old_id] = len(database)
    last = mapped[old_cut + len(steps)]
    if database[last - 1] != [-decision]:
        raise ValueError("missing discharged decision clause")
    return last


def join(original, guard, decision, yes, no):
    database = list(original) + [(lit,) for lit in guard]
    result = []
    left = discharge_child(original, guard, decision, yes, database, result)
    right = discharge_child(original, guard, -decision, no, database, result)
    hints = unit_chain(database, [], [left, right], False)
    result.append([[], hints])
    replay(original, guard, result)
    return result


def main(index, target):
    original, _, _ = read_inputs(root / "inputs")
    source = root / "frontier" / "subtrees" / str(index)
    tree = json.loads((source / "tree.json").read_bytes())
    available = json.loads((source / "result.json").read_bytes())
    signed = (root / "frontier" / "signed-separation.json").read_bytes()
    if hashlib.sha256(signed).hexdigest() != tree["source"]:
        raise ValueError("subtree does not match the pinned frontier file")
    if tree["parent"] != index or available["parent"] != index or tree["cube"] != json.loads(signed)["frontier"][index]["cube"]:
        raise ValueError("wrong frontier index or original parent cube")
    closed = set(available["checked"])
    pending = set(available["remaining"])
    if closed & pending or closed | pending != set(tree["guards"]):
        raise ValueError("leaf partition mismatch")
    target.mkdir(parents=True, exist_ok=True)
    outcomes = []

    def visit(node, guard, address):
        if "leaf" in node:
            if node["leaf"] != address or tree["guards"][address] != guard:
                raise ValueError("recorded leaf does not match binary guard")
            if address not in closed:
                return None
            cert = json.loads(gzip.decompress((source / f"case-{address}.json.gz").read_bytes()))
            if cert["frontier_index"] != index or cert["path"] != address or cert["cube"] != guard or cert["original_clauses"] != len(original):
                raise ValueError("wrong leaf certificate")
            return cert
        var = node["variable"]
        if not 1 <= var <= 278 or var in guard or -var in guard:
            raise ValueError("invalid binary split")
        yes = visit(node["when_true"], [var, *guard], address+"T")
        no = visit(node["when_false"], [-var, *guard], address+"F")
        if yes is None or no is None:
            return None
        steps = join(original, guard, var, yes, no)
        rec = {"frontier_index":index, "path":address, "cube":guard,
               "original_clauses":len(original), "steps":steps}
        raw = (json.dumps(rec, separators=(",", ":"))+"\n").encode()
        name = f"case-{address}.json.gz"
        (target/name).write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))
        outcomes.append({"parent":address,"original_guard":guard,"split_variable":var,
                         "children":[address+"T",address+"F"],"verified_steps":len(steps),
                         "final_clause":[],"uncompressed_sha256":hashlib.sha256(raw).hexdigest()})
        print(f"frontier {index}/{address}: independently replayed {len(steps)} original-clause steps", flush=True)
        return rec

    complete = visit(tree["tree"], tree["cube"], "r") is not None
    record = {"index":index,"original_formula_clauses":len(original),
              "source_separation_sha256":tree["source"],"original_frontier_parent_closed":complete,
              "original_leaf_count":len(tree["guards"]),"previously_checked_leaves":len(closed),
              "original_pending_leaf_addresses":sorted(pending),"joined":outcomes,"whole_h4":False}
    (target/"joins.json").write_text(json.dumps(record,indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("index", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    main(args.index, args.output)
