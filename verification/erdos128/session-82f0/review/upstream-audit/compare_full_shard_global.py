#!/usr/bin/env python3
"""Lead comparison of original ZIPs and cross-agent shared foundation objects.

SESSION_ID: sess-20261211-2255-82f0. No Lean process, object extraction, remote
write, selector mutation, or full-donor assertion. Run before declaring a new
archive ready list final. Frozen original authenticators and outputs are preserved.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import re
import subprocess
import zipfile

parser = argparse.ArgumentParser()
parser.add_argument("--directory", type=Path, required=True)
parser.add_argument("--repository", type=Path, required=True)
args = parser.parse_args()
D, R = args.directory.resolve(), args.repository.resolve()
P = "verification/erdos128/session-82f0/shards/full/receipts/48927245556"
BASE = "63d64212e092ed843c250c09b96f1eb7c1276224"


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read(path):
    return json.loads(path.read_bytes())


def dump(path, value):
    path.write_bytes((json.dumps(value, sort_keys=True, indent=2) + "\n").encode())


def split(profile):
    modules = profile["modules"]
    leaves = [m for m in modules if re.fullmatch(r"E128Session82f0\.FullExplicit\.Baseline\.Cell\d{4}", m["module"])]
    foundations = [m for m in modules if m["module"] != "E128Expected82f0" and m not in leaves]
    assert len(foundations) == 13 and len(modules) == len(leaves) + 14
    assert all(m["exported_object_bytes_independently_verified"] for m in leaves + foundations)
    return leaves, foundations


def module_bindings(modules):
    return {m["module"]: {k: m[k] for k in ["bytes", "sha256", "git_blob"]} for m in modules}


baseline = json.loads(subprocess.check_output([
    "git", "show", BASE + ":" + P + "/s08/timing-and-object-profile.json"], cwd=R))
_, bf = split(baseline)
baseline_objects = module_bindings(bf)
audit = read(D / "authenticated-receipt.json")
sid = audit["shard_id"]
assert sid in [f"s{i:02d}" for i in range(16)]
assert audit["status"] == "AUTHENTICATED_FULL_SHARD_PASS_CONDITIONAL_ONLY"
assert audit["run_id"] == 48927245556
assert audit["source_commit"] == "7098ae7a2503e3ad94f5013b83c111c1f370e481"
assert audit["activation_head"] == "32d9304523068a7ce8befc6c5cf74dddf3ad68b6"
assert audit["authenticator"]["sha256"] == "e64d97388eead05e6af13a12fa36e07471577726cd29e6c480403e307ae09cce"
assert binding((Path(__file__).parent / "authenticate_full_shard.py").read_bytes()) == audit["authenticator"]
ready = read(D / "archive-ready.json")
assert ready["session_id"] == "sess-20261211-2255-82f0" and ready["role"] == sid
for item in ready["files"]:
    path = R / item["path"]
    assert path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(R)
    assert binding(path.read_bytes()) == {k: item[k] for k in ["bytes", "sha256", "git_blob"]}
leaves, foundations = split(read(D / "timing-and-object-profile.json"))
metadata = read(D / "github-artifacts.json")["artifacts"]
for role in ["receipt", "objects"]:
    path = D / (role + ".zip")
    assert path.is_file() and not path.is_symlink()
    sha, size = hashlib.sha256(), 0
    with path.open("rb") as stream:
        while block := stream.read(1048576):
            sha.update(block)
            size += len(block)
    expected = audit["artifacts"][role]
    original = next(a for a in metadata if a["id"] == expected["artifact_id"])
    assert size == expected["bytes"] == original["size_in_bytes"]
    assert sha.hexdigest() == expected["sha256"]
    assert original["digest"] == "sha256:" + sha.hexdigest()
    assert original["workflow_run"]["id"] == audit["run_id"]
    assert original["workflow_run"]["head_sha"] == audit["activation_head"]
streamed = []
with zipfile.ZipFile(D / "objects.zip") as archive:
    for module in foundations:
        name = "objects/" + module["module"].replace(".", "/") + ".olean"
        info = archive.getinfo(name)
        size, sha = 0, hashlib.sha256()
        git_hash = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
        with archive.open(info) as stream:
            while block := stream.read(1048576):
                size += len(block)
                sha.update(block)
                git_hash.update(block)
        record = {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git_hash.hexdigest()}
        assert record == baseline_objects[module["module"]]
        assert record == {k: module[k] for k in record}
        streamed.append({"module": module["module"], **record})
comparisons = []
for other in sorted((R / P).iterdir()):
    if other.name == sid or not (other / "measured-shard-footprint.json").is_file():
        continue
    prior = read(other / "authenticated-receipt.json")
    pl, pf = split(read(other / "timing-and-object-profile.json"))
    assert all(prior[k] == audit[k] for k in ["run_id", "source_commit", "activation_head", "status"])
    assert module_bindings(pf) == baseline_objects
    assert not ({m["module"] for m in leaves} & {m["module"] for m in pl})
    comparisons.append({"shard_id": other.name,
                        "authenticated_receipt": binding((other / "authenticated-receipt.json").read_bytes())})
report = {
    "session_id": "sess-20261211-2255-82f0",
    "status": "LEAD_ORIGINAL_ZIP_AND_GLOBAL_SHARED_OBJECT_COMPARISON_PASS",
    "reviewed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "run_id": audit["run_id"], "shard_id": sid,
    "authenticated_receipt": binding((D / "authenticated-receipt.json").read_bytes()),
    "authenticator": audit["authenticator"], "lead_comparator": binding(Path(__file__).read_bytes()),
    "baseline_s08_durable_commit": BASE,
    "original_receipt_zip": audit["artifacts"]["receipt"], "objects_zip": audit["artifacts"]["objects"],
    "independently_streamed_shared_objects": streamed,
    "shared_serialized_bytes": sum(m["bytes"] for m in streamed),
    "all_13_match_baseline_bytes": True, "disjoint_leaf_coverage_compared": comparisons,
    "original_audits_or_receipt_bytes_modified": False, "no_olean_extracted": True,
    "conditional_shard_only": True, "registered_stock_verdict": None,
}
target = R / P / sid
report_path = target / "global-shared-object-comparison.json"
assert not report_path.exists(), "Run once before the new ready list is declared final"
dump(report_path, report)
manifest_path = target / "archive-manifest.json"
manifest = read(manifest_path)
manifest["files"].append({"path": report_path.name, **binding(report_path.read_bytes())})
dump(manifest_path, manifest)
for item in ready["files"]:
    if item["path"] == str(manifest_path.relative_to(R)):
        item.update(binding(manifest_path.read_bytes()))
ready["files"].append({"path": str(report_path.relative_to(R)), **binding(report_path.read_bytes())})
dump(D / "archive-ready.json", ready)
print(json.dumps({"shard_id": sid, "ready_list": str(D / "archive-ready.json"),
                  "files": len(ready["files"]), "bytes": sum(f["bytes"] for f in ready["files"]),
                  "comparison": binding(report_path.read_bytes()),
                  "prior_shards": [x["shard_id"] for x in comparisons]}, indent=2))
