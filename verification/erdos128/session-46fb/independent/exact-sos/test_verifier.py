"""Acceptance and adversarial rejection checks on immutable actual D2 leaves.

These tests do not prove the donor. They exercise mathematical checks and
coverage/provenance failure modes using the fixed first17-record snapshot.
"""
import copy
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import verify_d2_sos as v


HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "fixtures-first17/snapshot.json"
manifest = v.read_json(FIXTURE.read_bytes())
ORIGINAL = [(row["name"], v.read_json((FIXTURE.parent / row["name"]).read_bytes()))
            for row in manifest["files"]]
results = []


def test(name, action, reject=False):
    start = time.perf_counter()
    try:
        detail = action()
    except v.VerificationError as exc:
        if not reject:
            raise
        results.append({"test": name, "result": "expected_rejection", "reason": str(exc),
                        "seconds": time.perf_counter() - start})
    else:
        if reject:
            raise RuntimeError("INVALID INPUT ACCEPTED: " + name)
        results.append({"test": name, "result": "expected_acceptance", "detail": detail,
                        "seconds": time.perf_counter() - start})


def record(records, name="leaf-00012.json"):
    return next(value for key, value in records if key == name)


def mutate(edit):
    records = copy.deepcopy(ORIGINAL)
    edit(records)
    return v.verify_records(records)


def edit_leaf(edit):
    return lambda: mutate(lambda rows: edit(record(rows)["tree"][1]))


def packet_from_leaf():
    return dict(alpha="2/5", orientation=[[0, 5]], domain=copy.deepcopy(v.DOMAIN),
                binding=v.BINDING, tree=copy.deepcopy(record(ORIGINAL, "leaf-00017.json")["tree"]))


def check_baseline():
    report = v.verify_snapshot(FIXTURE)
    assert report["oriented_domain_covered"] is False
    assert report["open_frontier_count"] == 4
    assert report["totals"]["leaves"] == 7
    assert report["totals"]["squares"] == 9
    assert report["totals"]["matrix_entries_checked"] == 1372
    return {"frontier": 4, "leaves": 7, "squares": 9, "matrix_entries": 1372}


test("actual immutable partial cache", check_baseline)


def arbitrary_numeric_metadata():
    report = mutate(lambda rows: [row.update(bound=10**80, moment="unused",
                                               adjacency="unused", target=-123)
                                 for _, row in rows])
    assert report["totals"]["leaves"] == 7 and not report["oriented_domain_covered"]
    return "Proof acceptance does not inspect solver bound/moment/adjacency/target metadata."


test("numeric solver acceptance ignored", arbitrary_numeric_metadata)
test("negative product coefficient", edit_leaf(lambda p: p[0][0].__setitem__(2, "-1")), True)
test("product index beyond cell", edit_leaf(lambda p: p[0][0].__setitem__(1, 100000)), True)
test("negative square coefficient", edit_leaf(lambda p: p[2][0].__setitem__(1, "-1")), True)
test("wrong square dimension", edit_leaf(lambda p: p[2][0][0].pop()), True)
test("Boolean square entry rejected", edit_leaf(lambda p: p[2][0][0].__setitem__(0, True)), True)
test("oversized square causes negative residual",
     edit_leaf(lambda p: p[2].append([[1] + [0] * 13, "1000000"])), True)
test("zero half mixture weight", edit_leaf(lambda p: p[1][0].__setitem__(2, "0")), True)
test("mixture no longer sums to one", edit_leaf(lambda p: p[1][0].__setitem__(2, "2")), True)
test("floating half weight rejected", edit_leaf(lambda p: p[1][0].__setitem__(2, 0.25)), True)
test("pivot already selected", edit_leaf(lambda p: p[1][0].__setitem__(
    0, p[1][0][0] | (1 << p[1][0][1]))), True)
test("missing high-capacity proof", edit_leaf(lambda p: p[1][0].__setitem__(4, [])), True)
test("dual index outside path", edit_leaf(lambda p: p[1][0][3].append([100000, "1"])), True)


def negative_capacity_dual(payload):
    for half in payload[1]:
        for dual in half[3:5]:
            for term in dual:
                if term[0] > 0:
                    term[1] = "-1"
                    return
    raise RuntimeError("Fixture lacks a non-mass capacity dual")


test("negative facet multiplier in capacity dual", edit_leaf(negative_capacity_dual), True)
test("source hash substitution", lambda: mutate(lambda rows: record(rows)["sources"].__setitem__(
    "rlt_search.py", "0" * 64)), True)
test("graph edge substitution", lambda: mutate(lambda rows: record(rows)["domain"]["edges"].pop()), True)
test("heavy-set substitution", lambda: mutate(lambda rows: record(rows)["domain"]["heavy"].pop()), True)
test("orientation substitution", lambda: mutate(lambda rows: record(rows)["domain"].__setitem__(
    "orientation", [[5, 0]])), True)
test("alpha substitution", lambda: mutate(lambda rows: record(rows).__setitem__("alpha", "3/8")), True)
test("binding substitution", lambda: mutate(lambda rows: record(rows).__setitem__("binding", "0" * 64)), True)
test("missing root", lambda: v.verify_records([(n, r) for n, r in ORIGINAL if n != "node-00001.json"]), True)
test("orphan descendants after missing ancestor",
     lambda: v.verify_records([(n, r) for n, r in ORIGINAL if n != "node-00002.json"]), True)
test("wrong signed ancestry", lambda: mutate(lambda rows: record(rows)["path"][0][0].__setitem__(
    0, 1)), True)
test("declared depth mismatch", lambda: mutate(lambda rows: record(rows).__setitem__("depth", 0)), True)


def duplicate_signed_path(rows):
    item = copy.deepcopy(record(rows))
    item["node"] = 99999
    rows.append(("leaf-99999.json", item))


test("duplicate signed path", lambda: mutate(duplicate_signed_path), True)
test("conditional leaf relabeled full", lambda: v.verify_packet(packet_from_leaf()), True)


def extra_premise():
    packet = packet_from_leaf()
    packet["initial_assumptions"] = record(ORIGINAL)["path"]
    return v.verify_packet(packet)


test("extra premise in full packet", extra_premise, True)


def closed_conditional_subtree():
    item = record(ORIGINAL)
    path = v.signed_path(item["path"])
    a = [1, 0, 0, 0, 0, -1] + [0] * 8
    tree = ["b", a, "0", item["tree"], item["tree"]]
    leaves = []
    splits = v.check_tree(tree, v.base_rows() + list(path), path, leaves)
    assert splits == 1 and len(leaves) == 2
    return "Both exhaustive sides checked under the pre-existing conditional path; no global claim."


test("two-sided tree recursion under an authenticated conditional cell", closed_conditional_subtree)
test("missing branch child", lambda: v.check_tree(
    ["b", [1] + [0] * 13, "0", record(ORIGINAL)["tree"]], v.base_rows(), (), []), True)
test("duplicate JSON key", lambda: v.read_json('{"alpha":"2/5","alpha":"3/8"}'), True)


def immutable_snapshot_hash():
    with tempfile.TemporaryDirectory(prefix="test-hash-", dir=HERE) as tmp:
        copy_dir = Path(tmp) / "fixed"
        shutil.copytree(FIXTURE.parent, copy_dir)
        path = copy_dir / "leaf-00012.json"
        changed = v.read_json(path.read_bytes())
        changed["bound"] = -123
        path.write_text(json.dumps(changed))
        return v.verify_snapshot(copy_dir / "snapshot.json")


test("snapshot byte mutation rejected even for ignored numeric field", immutable_snapshot_hash, True)


def require_complete_cli():
    with tempfile.TemporaryDirectory(prefix="test-complete-", dir=HERE) as tmp:
        receipt = Path(tmp) / "receipt.json"
        command = [sys.executable, str(HERE / "verify_d2_sos.py"), "check", "--snapshot",
                   str(FIXTURE), "--output", str(receipt), "--require-complete"]
        process = subprocess.run(command, capture_output=True, text=True, timeout=30)
        assert process.returncode == 2, (process.returncode, process.stderr)
        report = v.read_json(receipt.read_bytes())
        assert report["oriented_domain_covered"] is False and report["open_frontier_count"] == 4
        return {"exit_code": 2, "open_frontier": 4}


test("partial cache cannot pass require-complete gate", require_complete_cli)
report = {"session_id": v.SESSION, "status": "all_expected_outcomes_matched",
          "test_count": len(results), "results": results,
          "reviewer_sha256": hashlib.sha256((HERE / "verify_d2_sos.py").read_bytes()).hexdigest(),
          "test_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          "fixture_manifest_sha256": hashlib.sha256(FIXTURE.read_bytes()).hexdigest(),
          "lean_kernel_verdict": False, "registered_root_proved": False}
target = HERE / "test-receipt.json"
target.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": report["status"], "tests": len(results), "receipt": str(target),
                  "sha256": hashlib.sha256(target.read_bytes()).hexdigest()}))
