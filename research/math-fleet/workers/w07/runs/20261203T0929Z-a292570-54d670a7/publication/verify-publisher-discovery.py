"""Reproduce the two w07 candidates in one read-only invocation of the pinned publisher.
Pass a math-work Git cache containing the immutable objects listed in the receipt.
Set refs/remotes/oma-publisher/workers/w07 to the receipt's worker tip in that cache.
The output describes this target pair only. No scheduler entry point is run.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("cache", type=Path)
parser.add_argument("receipt", type=Path)
args = parser.parse_args()
cache = args.cache.resolve()
os.environ.update(GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="file", GIT_OPTIONAL_LOCKS="0")
main = "c711d2cb557501d7a5b28d8868bd29b5d64d7255"
control = "d7edbf369e285e55e091cd8eaaa175d62333dfc7"
worker = "41aa9e05f7e17ee6bdd1c9ec9c2782d1b71412db"
anchor = "refs/remotes/oma-publisher/workers/w07"
publisher = "tools/oma_publish.py"
control_file = "research/math-fleet/CONTROL.json"
expectations = {
    "oeis-a292570.R1.H1": {
        "digest": "ea590bfb3388d62251b254f12443dc2ec68d7a9e5cba744b8d5bf5ba21935a69",
        "head": "ef25850d294d489f8b86d4dac47ac1ca8b1a6c1f",
        "receipt": "09ad24c2a2e7372ff3b162ff2c4625cea46542ee",
        "official_hash": "336eb66776c237c4704beffd2c0a2b3b8d9f2bce56d2345c2e49e5bedaec1b8a",
        "review_file": "review/final-verdict.json",
        "blob": "dd325afe455044e5a88226cf02bad1c91607fb3c",
        "folder": "research/math-fleet/workers/w07/runs/20261203T0929Z-a292570-54d670a7",
    },
    "oeis-a265733.R1.H1": {
        "digest": "9aac2ba772cb47a3283372f7db2d39926636d89ebd2c59e58c37a611beb3091b",
        "head": "3a3698cb726eecb1be7568065892e525af306c56",
        "receipt": "be089268bc42ea7721a1e0ad97f09f7ff6f5fa38",
        "official_hash": "976b49135ed68008de91aa90240628dc653fb1b0408da3456fae95c223dc554e",
        "review_file": "review/final-binding.json",
        "blob": "0021c5f02293ab3615a4fb18fe1ff93492c21642",
        "folder": "research/math-fleet/workers/w07/runs/20261203T0756Z-a265733-54d670a7-helper",
    },
}
def git(*args):
    return subprocess.check_output(["git", "-C", str(cache), *args])
def rev(name):
    return git("rev-parse", name).decode().strip()
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
def read(commit, path):
    oid = rev(commit + ":" + path)
    raw = git("cat-file", "blob", oid)
    return raw, {"commit": commit, "path": path, "git_blob": oid, "sha256": digest(raw)}

assert rev(anchor) == worker
src, code_info = read(main, publisher)
assert code_info["sha256"] == "815a95fc7a5bf331dfefea266cc75be74194f44c14cb92a5a3dfc914ffc9c994"
assert code_info["git_blob"] == "8d95e965def90f2e2b64c70fb78980755c07bd72"
raw_control, control_info = read(control, control_file)
registry = json.loads(raw_control)
assert registry["revision"] == 1138
ns = {"__name__": "oma_publisher_independent_readonly", "__file__": publisher}
exec(compile(src, publisher, "exec"), ns)
evidence = []
for target, exp in expectations.items():
    path = f"proofs/{target}.lean"
    entry = registry["targets"][target]
    assert entry["record"]["stage"] == "official_checked" and entry["record"]["owner"] == "w07"
    assert entry["lease"] is None and entry["publish_intent"] is None
    ev = entry["record"]["evidence"]
    assert ev["artifact"]["target_id"] == target and ev["artifact"]["path"] == path
    assert ev["artifact"]["head_sha"] == ev["official_local"]["head_sha"] == exp["head"]
    assert all(ev[e]["proof_sha256"] == exp["digest"] for e in ["artifact","official_local","independent_review","kernel"])
    assert ev["official_local"]["verdict"] == "accepted" and ev["independent_review"]["verdict"] == "pass"
    assert ev["independent_review"]["reviewer_id"] and ev["independent_review"]["reviewer_id"] != "w07"
    receipt = exp["receipt"]
    folder = exp["folder"]
    marker_bytes, marker_info = read(worker, folder + "/publisher-ready.json")
    marker = json.loads(marker_bytes)
    assert (marker["path"], marker["sha256"], marker["receipt_commit"],marker["candidate_head"]) == (path,exp["digest"],receipt,exp["head"])
    assert ev["official_local"]["verdict_ref"] == marker["verdict_ref"] and ev["independent_review"]["report_ref"] == marker["independent_review_ref"]
    vr, vf = ns["receipt_location"](marker["verdict_ref"])
    rr, rf = ns["receipt_location"](marker["independent_review_ref"])
    assert vr == rr == receipt and rf == folder + "/" + exp["review_file"]
    assert vf.startswith(folder + "/receipts/") and vf.endswith("/verdict.json")
    vb, vi = read(receipt, vf)
    rb, ri = read(receipt, rf)
    pb, pi = read(receipt, folder + "/" + path)
    vd = json.loads(vb)
    assert vd["verdict"] == "accepted" and vd["file"] == path and vd["errors"] == []
    assert vi["sha256"] == exp["official_hash"] and pi["sha256"] == exp["digest"] and pi["git_blob"] == exp["blob"]
    if target == "oeis-a292570.R1.H1":
        assert ri["sha256"] == "bd5c0c7ea1ca15b426f8fdb3ffab6f2aaacf57a6f7061b71fac916767b5af315"
        assert json.loads(rb)["git_candidate"]["commit"] == exp["head"] and json.loads(rb)["official_result"]["verdict"] == "accepted"
    else:
        assert ri["sha256"] == "45cd161b08010286ca3cbe72d0f6d02399c125bc009f5ecf6391df36c8142176"
        assert json.loads(rb)["artifact"]["head_sha"] == exp["head"] and json.loads(rb)["independent_review"]["verdict"] == "pass"
    evidence.append({"target":target,"path":path,"bytes":len(pb),"candidate_head":exp["head"],"proof":pi,"marker":marker_info,"official_verdict":vi,"independent_review":ri,"receipt_commit":receipt,"folder":folder,"stage":entry["record"]["stage"],"owner":entry["record"]["owner"],"reviewer_id":ev["independent_review"]["reviewer_id"],"target_lease":entry["lease"],"publish_intent":entry["publish_intent"]})

# Invoke this function exactly once with the full released CONTROL. Select observations afterwards.
rows = list(ns["checked_worker_candidates"](cache, registry))
for item in evidence:
    matches = [row for row in rows if row["path"] == item["path"]]
    assert len(matches) == 1
    row = matches[0]
    assert row["folder"] == item["folder"] and row["receipt_commit"] == item["receipt_commit"] and row["worker"] == "w07"
    assert digest(row["source"]) == row["digest"] == item["proof"]["sha256"] and len(row["source"]) == item["bytes"]
    item["exact_path_matches"] = len(matches)
result = {
    "verified_utc": datetime.datetime.now(datetime.UTC).isoformat(),
    "outcome": "Both accepted w07 proofs were returned exactly once by exact upstream path after the A292570 target-only release.",
    "repository": "tharunekam/math-work", "publisher_source":code_info,
    "source_provenance": "Current GitHub main resolved and read before invoking. Earlier afdfa861132b9cd54315240ec8d650e112bf764cc0983f0c337cbb23c2006be4 predates retired-batch changes; the actual discovery routine and helpers are unchanged.",
    "function": "list(checked_worker_candidates(math_work, full_released_CONTROL))",
    "calls": 1, "control":control_info,"control_revision":registry["revision"],"control_updated_at":registry["updated_at"],
    "worker_ref":anchor,"worker_commit":worker,"control_target_count":len(registry["targets"]),"targets":evidence,
    "scope": "Only these two targets are asserted. The local object view contains the required immutable blobs and w07 marker ref. No scheduler, new Lean check, Git push, external submission or PR was performed by this verification.",
    "reproduction": "Prepare a Git cache of the immutable publisher, CONTROL, proof, marker, receipt and review commits in this record. Expose the worker commit as refs/remotes/oma-publisher/workers/w07. Run verify-publisher-discovery.py CACHE RECEIPT. Other worker records are outside scope.",
    "verifier_sha256":digest(Path(__file__).read_bytes()),
}
args.receipt.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
print(json.dumps({"receipt":str(args.receipt),"sha256":digest(args.receipt.read_bytes()),"counts":{e["target"]:e["exact_path_matches"] for e in evidence}}))
