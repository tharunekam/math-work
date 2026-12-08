"""Recheck the exact 681-candidate manifest crosswalk and maximal prefix cover.

This is an inventory checker, not a RUP checker or an ordinary Lean verdict.
Run: python3 research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/verification/composition/verify-candidate-681.py
"""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AUDIT = json.loads((HERE / "candidate-681-geometric-manifest-audit.json").read_bytes())

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def authenticated(path, expected):
    raw = path.read_bytes()
    assert blob(raw) == expected, path
    return raw

def read_json(path, expected):
    return json.loads(authenticated(path, expected))

def signed_key(guard):
    assert len(guard) == len(set(map(abs, guard)))
    return tuple(sorted(guard))

pins = AUDIT["source_blobs"]
tree_source = authenticated(ROOT / "frontier/historical-cover/HistoricalCover.lean", pins["tree"]).decode()
ledger = read_json(ROOT / "inputs/ledger.json", pins["ledger"])
accepted = read_json(HERE / "accepted-591-geometric-components.json", pins["accepted591"])
global_inventory = read_json(HERE / "global-reconciled-inventory-v19.json", pins["global1061"])
w02 = read_json(HERE / "w02-118-geometric-historical-replay.json", pins["geometric_archive_audit"])

trees = {}
for name, term in re.findall(r"(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)", tree_source):
    tokens = re.findall(r"\(|\)|\.split|\.leaf|part\d+|\d+", term)
    assert "".join(tokens) == "".join(term.split())
    it = iter(tokens)
    def parse():
        token = next(it)
        if token == ".leaf":
            return None
        if token in trees:
            return trees[token]
        assert token == "(" and next(it) == ".split"
        var = int(next(it)) + 1
        assert 1 <= var <= 278
        yes, no = parse(), parse()
        assert next(it) == ")"
        return var, yes, no
    trees[name] = parse()
    assert next(it, None) is None

guards = []
def walk(node, path):
    if node is None:
        guards.append(path)
        return
    var, yes, no = node
    walk(yes, path + [var])
    walk(no, path + [-var])
walk(trees["historicalTree"], [])
assert len(guards) == len(set(map(signed_key, guards))) == 2191
archive_rows = {r["ledger_index"]: r for r in w02["records"]}
seen = set()
totals = dict(steps=0, full_hints=0, sliced_hints=0)
for cohort in AUDIT["manifests"]:
    tag = cohort["cohort"]
    first, second = tag.split("-")
    mf = read_json(ROOT / "verification/w02-geometric-kernels" / f"replay-manifest-{tag}.json", cohort["blob"])
    assert mf["cohort"]["start"] == int(first) * 5 and len(mf["records"]) == 10
    assert [r["terminal_id"] for r in mf["records"]] == cohort["terminal_ids"]
    for row in mf["records"]:
        tid, idx = row["terminal_id"], row["ledger_index"]
        assert tid not in seen
        seen.add(tid)
        assert signed_key(row["guard"]) == signed_key(guards[tid])
        assert row["guard"] == ledger[idx]["cube"]
        inherited = archive_rows[idx]
        assert (inherited["terminal_id"], inherited["offset"], inherited["bytes"]) == (tid, row["source_offset"], row["source_bytes"])
    for k in totals:
        assert cohort[k] == mf["totals"][k]
        totals[k] += cohort[k]
    assembly = "W02GeometricAssembly" + ("" if first == "00" else tag.replace("-", "_"))
    assembly_source = (ROOT / "verification/w02-geometric-kernels" / (assembly + ".lean")).read_text()
    assert f"namespace Green17Bridge.Historical.{assembly}" in assembly_source
    assert f"W02Geometric{first}.guards ++ W02Geometric{second}.guards" in assembly_source
    for group in (first, second):
        assert f"exact W02Geometric{group}.excludes cube h" in assembly_source
assert totals == AUDIT["totals"]
assert seen == set(w02["additional_relative_to_767"]) and len(seen) == 100
base = set(accepted["distinct_certified_terminal_ids"])
assert len(base) == 591
assert seen & base == set(AUDIT["overlap_with_591"]) == set(accepted["new_exact_ids"])
union = base | seen
assert union == set(AUDIT["distinct_candidate_ids"]) and len(union) == 681
assert union <= set(global_inventory["union_ids"]) and len(set(global_inventory["union_ids"])) == 1061
assert AUDIT["remaining_ids"] == [i for i in range(2191) if i not in union]

cursor = 0
def prune(node, path):
    global cursor
    if node is None:
        tid = cursor
        cursor += 1
        return (True, [dict(guard=path, terminals=[tid])]) if tid in union else (False, [])
    var, yes, no = node
    ac, a = prune(yes, path + [var])
    bc, b = prune(no, path + [-var])
    if ac and bc:
        return True, [dict(guard=path, terminals=[i for row in a+b for i in row["terminals"]])]
    return False, a+b

closed, blocks = prune(trees["historicalTree"], [])
assert not closed and cursor == 2191
assert blocks == AUDIT["maximal_closed_prefixes"]
assert len(blocks) == 364 and sum(len(b["terminals"]) > 1 for b in blocks) == 74
assert sorted(i for b in blocks for i in b["terminals"]) == sorted(union)
assert AUDIT["kernel_verdict"] is None and not AUDIT["root_proved"]
print("681 candidate guards; 1510 remaining; 364 maximal closed prefixes (74 nontrivial); 100 exact inherited manifest bindings.")
print("Not a new RUP replay, kernel verdict, or proof of H4.")
