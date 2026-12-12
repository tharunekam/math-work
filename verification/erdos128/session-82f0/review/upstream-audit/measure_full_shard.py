#!/usr/bin/env python3
"""Add measured serialization/timing and shared-object comparisons to a new archive.

Original authenticators, profiles, receipts and ZIPs remain byte-identical.
This derived report makes no prediction about final process memory.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re

SESSION_ID = "sess-20261211-2255-82f0"
parser = argparse.ArgumentParser()
parser.add_argument("--directory", required=True, type=Path)
parser.add_argument("--repository", required=True, type=Path)
args = parser.parse_args()
D, R = args.directory.resolve(), args.repository.resolve()


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read(path):
    return json.loads(path.read_bytes())


def dump(path, value):
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def stats(values):
    return {"count": len(values), "total": sum(values),
            "minimum": min(values), "maximum": max(values)}


def split(profile):
    modules = profile["modules"]
    leaves = [m for m in modules if re.fullmatch(r"E128Session82f0\.FullExplicit\.Baseline\.Cell\d{4}", m["module"])]
    foundations = [m for m in modules if m["module"] != "E128Expected82f0" and m not in leaves]
    guard = next(m for m in modules if m["module"] == "E128Expected82f0")
    assert len(foundations) == 13 and len(modules) == len(leaves) + 14
    assert len({m["module"] for m in modules}) == len(modules)
    assert all(m["exported_object_bytes_independently_verified"] for m in leaves + foundations)
    return leaves, foundations, guard


profile = read(D / "timing-and-object-profile.json")
audit = read(D / "authenticated-receipt.json")
assert audit["status"] == "AUTHENTICATED_FULL_SHARD_PASS_CONDITIONAL_ONLY"
leaves, foundations, guard = split(profile)
objects = {m["module"]: {k: m[k] for k in ["bytes", "sha256", "git_blob"]} for m in foundations}
compared = []
for sibling in sorted(D.parent.iterdir()):
    if sibling == D or not (sibling / "authenticated-receipt.json").is_file():
        continue
    prior = read(sibling / "authenticated-receipt.json")
    assert prior["status"] == audit["status"]
    assert prior["run_id"] == audit["run_id"] and prior["source_commit"] == audit["source_commit"]
    prior_leaves, prior_foundations, _ = split(read(sibling / "timing-and-object-profile.json"))
    assert not ({m["module"] for m in leaves} & {m["module"] for m in prior_leaves}), "Duplicate conditional leaf coverage"
    prior_objects = {m["module"]: {k: m[k] for k in ["bytes", "sha256", "git_blob"]} for m in prior_foundations}
    assert objects == prior_objects, "Shared foundation object bytes differ"
    compared.append({"shard_id": prior["shard_id"],
                     "authenticated_receipt": binding((sibling / "authenticated-receipt.json").read_bytes()),
                     "all_13_shared_objects_byte_identical": True,
                     "leaf_module_sets_disjoint": True})

commands_raw = (D / "raw/evidence/commands.json").read_bytes()
commands = json.loads(commands_raw)
largest = max(leaves, key=lambda m: m["bytes"])
report = {
    "session_id": SESSION_ID, "run_id": audit["run_id"], "shard_id": audit["shard_id"],
    "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "scope": "Measured original source-object serialization and command timings only; no final RAM prediction or full donor assertion",
    "input_profile": binding((D / "timing-and-object-profile.json").read_bytes()),
    "input_original_commands": binding(commands_raw),
    "leaf_objects": {
        "count": len(leaves), "total_bytes": sum(m["bytes"] for m in leaves),
        "total_zip_compressed_bytes": sum(m["object_compressed_bytes"] for m in leaves),
        "maximum_single_leaf": {k: largest[k] for k in ["module", "bytes", "sha256", "git_blob"]},
        "strict_compile_seconds": stats([m["seconds"]["strict_compile"] for m in leaves]),
        "fresh_kernel_seconds": stats([m["seconds"]["fresh_kernel"] for m in leaves]),
    },
    "shared_foundation_objects": {
        "count": len(foundations), "total_bytes": sum(m["bytes"] for m in foundations),
        "total_zip_compressed_bytes": sum(m["object_compressed_bytes"] for m in foundations),
        "modules": [{"module": name, **value} for name, value in sorted(objects.items())],
    },
    "shared_object_comparisons": compared,
    f"all_{len(profile['modules'])}_gates_seconds": {
        kind: stats([m["seconds"][kind] for m in profile["modules"]])
        for kind in ["strict_compile", "fresh_kernel"]},
    "source_git_show_command_seconds": stats([c["seconds"] for c in commands if re.fullmatch(r"source-\d{3}", c["label"])]),
    "reserved_guard_object_not_exported": guard,
    "excluded_from_import_footprint": ["E128Expected82f0 shard-local guard", "external pinned Mathlib/package artifacts"],
    "serialized_bytes_are_not_peak_RSS": True, "full_donor_asserted": False,
}
target = R / "verification/erdos128/session-82f0/shards/full/receipts" / str(audit["run_id"]) / audit["shard_id"]
report_path = target / "measured-shard-footprint.json"
assert target.is_dir() and not report_path.exists(), "Run only once before the archive ready list is declared stable"
dump(D / report_path.name, report)
report_path.write_bytes((D / report_path.name).read_bytes())
manifest_path = target / "archive-manifest.json"
manifest = read(manifest_path)
manifest["files"].append({"path": report_path.name, **binding(report_path.read_bytes())})
dump(manifest_path, manifest)
ready_path = D / "archive-ready.json"
ready = read(ready_path)
for item in ready["files"]:
    if item["path"] == str(manifest_path.relative_to(R)):
        item.update(binding(manifest_path.read_bytes()))
ready["files"].append({"path": str(report_path.relative_to(R)), **binding(report_path.read_bytes())})
dump(ready_path, ready)
print(json.dumps({"session_id": SESSION_ID, "shard_id": audit["shard_id"],
                  "leaf_count": len(leaves), "leaf_object_bytes": report["leaf_objects"]["total_bytes"],
                  "shared_foundation_bytes": report["shared_foundation_objects"]["total_bytes"],
                  "shared_comparisons": [x["shard_id"] for x in compared],
                  "archive_ready_list": str(ready_path), "files": len(ready["files"])}, indent=2))
