#!/usr/bin/env python3
"""Authenticate one actual full-D1 shard, preserving ZIP bytes and no extracted objects.

A passing shard remains conditional. The separately checked final assembly is
required for a full donor assertion. Raw receipt extraction is temporary only;
the original receipt ZIP and complete member index preserve the exact bytes.
"""
from pathlib import Path
import argparse
import datetime
import gzip
import hashlib
import json
import re
import stat
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--directory", required=True)
parser.add_argument("--repository", required=True)
parser.add_argument("--run", required=True, type=int)
parser.add_argument("--activation", required=True)
parser.add_argument("--source", required=True)
parser.add_argument("--shard", required=True)
parser.add_argument("--attempt", type=int, default=1)
args = parser.parse_args()
assert re.fullmatch(r"s(?:0[0-9]|1[0-5])", args.shard)
D, R = Path(args.directory).resolve(), Path(args.repository).resolve()
P = R / "verification/erdos128/session-82f0"
S, H, M = P / "shards/full", P / "harness", P / "full-source"


def bind(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def bound(entry):
    return {key: entry[key] for key in ("bytes", "sha256", "git_blob")}


def read(path):
    return json.loads(Path(path).read_bytes())


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def show(commit, path):
    return subprocess.check_output(["git", "show", commit + ":" + path], cwd=R)


def safe(path):
    assert isinstance(path, str) and path and not path.startswith("/")
    assert "\\" not in path and ":" not in path and all(x not in ("", ".", "..") for x in path.split("/"))
    return path


controls = []
for parent, names in ((H, ["common.py", "pins.json", "run.py", "prepare.py"]),
                      (M, ["materialize.py", "request.json", "commit-payload.txt"]),
                      (S, sorted(path.name for path in S.glob("*.py")))):
    for name in names:
        path = parent / name
        rel = str(path.relative_to(R))
        assert path.read_bytes() == show(args.activation, rel)
        controls.append({"path": rel, **bind(path.read_bytes())})
sys.path.insert(0, str(S))
import bundles as B

active_path = S / "active.json"
assert active_path.read_bytes() == show(args.activation, str(active_path.relative_to(R)))
active = read(active_path)
plan_path = R / active["plan"]["path"]
assert bind(plan_path.read_bytes()) == bound(active["plan"])
assert plan_path.read_bytes() == show(args.activation, active["plan"]["path"])
plan = B.validate_plan(read(plan_path))
assert plan["source_commit"] == args.source
assert subprocess.check_output(["git", "rev-parse", args.source + "^{tree}"], cwd=R).decode().strip() == plan["source_tree"]
spec = B.shard_spec(plan, args.shard)
identity = {"run_id": str(args.run), "run_attempt": str(args.attempt),
            "control_commit": args.activation, "workspace": "/home/runner/work/math-work/math-work"}

jobs = read(D / "github-jobs.json")["jobs"]
matches = [job for job in jobs if job["name"] == "shards (" + args.shard + ")"]
assert len(matches) == 1
job = matches[0]
assert job["run_id"] == args.run and job["status"] == "completed" and job["conclusion"] == "success"
artifacts = read(D / "github-artifacts.json")["artifacts"]
suffix = "-" + args.shard + "-" + str(args.run) + "-" + str(args.attempt)
selected = {}
for role in ("receipt", "objects"):
    matches = [a for a in artifacts if a["name"] == "e12882full-" + role + suffix]
    assert len(matches) == 1
    selected[role] = matches[0]
assert len({entry["id"] for entry in selected.values()}) == 2

archives, indexes, zip_bindings = {}, {}, {}
for role, metadata in selected.items():
    assert not metadata["expired"] and metadata["workflow_run"]["id"] == args.run
    assert metadata["workflow_run"]["head_sha"] == args.activation
    assert 0 < metadata["size_in_bytes"] < 100_000_000
    path = D / (role + ".zip")
    assert path.is_file() and not path.is_symlink() and path.stat().st_size == metadata["size_in_bytes"]
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1_048_576):
            digest.update(chunk)
    assert metadata["digest"] == "sha256:" + digest.hexdigest()
    archive, members, seen, total = zipfile.ZipFile(path), {}, set(), 0
    archives[role] = archive
    for info in archive.infolist():
        rel = safe(info.filename.rstrip("/") if info.is_dir() else info.filename)
        assert rel not in seen
        seen.add(rel)
        kind = stat.S_IFMT(info.external_attr >> 16)
        assert not info.flag_bits & 1 and kind in (0, stat.S_IFREG, stat.S_IFDIR)
        if info.is_dir():
            assert kind in (0, stat.S_IFDIR)
            continue
        assert kind in (0, stat.S_IFREG)
        total += info.file_size
        assert 0 <= info.file_size <= 256_000_000 and total <= 512_000_000
        sha = hashlib.sha256()
        blob = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
        count = 0
        with archive.open(info) as stream:
            while chunk := stream.read(1_048_576):
                sha.update(chunk)
                blob.update(chunk)
                count += len(chunk)
        assert count == info.file_size
        members[rel] = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest(),
                        "compressed_bytes": info.compress_size}
    indexes[role] = members
    zip_bindings[role] = {"artifact_id": metadata["id"], "artifact_name": metadata["name"],
                          "bytes": path.stat().st_size, "sha256": digest.hexdigest(),
                          "member_count": len(members), "expanded_bytes": total}

receipt_zip = archives["receipt"]
assert zip_bindings["receipt"]["expanded_bytes"] < 40_000_000
raw = D / "raw"
assert not raw.exists() or not any(raw.iterdir()), "Use a fresh temporary raw receipt directory"
for rel, entry in indexes["receipt"].items():
    assert not rel.endswith(".olean")
    path = raw / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(receipt_zip.read(rel))
    assert bind(path.read_bytes()) == bound(entry)

bundle = read(raw / "bundle.json")
assert bundle["kind"] == "E128_FULL_D1_CHECKED_OBJECT_BUNDLE"
assert bundle["identity"] == identity and bundle["shard_id"] == args.shard
assert bundle["cell_ids"] == spec["cell_ids"] and bundle["plan"] == bind(plan_path.read_bytes())
assert bundle["whole_domain_binding"] is False and bundle["registered_stock_verdict"] is None
assert bundle["reserved_guard_audit_objects_exported"] is False
paths = [entry["path"] for entry in bundle["receipt_files"]]
assert len(paths) == len(set(paths))
assert set(paths) | {"bundle.json", "receipt-SHA256SUMS"} == set(indexes["receipt"])
for entry in bundle["receipt_files"]:
    assert bound(indexes["receipt"][entry["path"]]) == bound(entry)
expected_index = "".join(indexes["receipt"][rel]["sha256"] + "  " + rel + "\n"
                         for rel in sorted(indexes["receipt"]) if rel != "receipt-SHA256SUMS")
assert receipt_zip.read("receipt-SHA256SUMS") == expected_index.encode()
assert (raw / "plan.json").read_bytes() == plan_path.read_bytes()
assert (raw / "source-materialization/plan.json").read_bytes() == plan_path.read_bytes()
for name in ("run.py", "prepare.py", "common.py", "pins.json"):
    assert (raw / "control/harness" / name).read_bytes() == show(args.activation, str((H / name).relative_to(R)))
control_code = {p.name for p in (raw / "control/shards-full").glob("*.py")}
assert control_code == {p.name for p in S.glob("*.py")}
for name in control_code:
    assert (raw / "control/shards-full" / name).read_bytes() == show(args.activation, str((S / name).relative_to(R)))
request_raw = (raw / "evidence/request.json").read_bytes()
assert request_raw == show(args.activation, spec["request"]["path"])
assert bind(request_raw) == bound(spec["request"])
request = json.loads(request_raw)
assert request["source_tree"] == plan["source_tree"]
for entry in request["modules"] + request.get("data", []):
    assert bind(show(args.source, entry["path"])) == bound(entry)

authentication = B.authenticate_proof(raw / "evidence", plan, spec, identity)
assert authentication == bundle["authentication"]
environment = B.authenticate_environment(raw / "environment", read(raw / "evidence/runtime.json"))
assert environment == bundle["environment_authentication"]
source = B.authenticate_materialization(raw / "source-materialization", plan, identity)
assert source == bundle["source_materialization"]

object_manifest_raw = archives["objects"].read("manifest.json")
object_manifest = json.loads(object_manifest_raw)
assert object_manifest == {"schema_version": 1, "shard_id": args.shard, "identity": identity,
                           "bundle": bind((raw / "bundle.json").read_bytes()), "objects": bundle["objects"]}
assert [entry["module"] for entry in bundle["objects"]] == spec["exports"]
assert set(indexes["objects"]) == {"manifest.json"} | {"objects/" + B.module_path(name) for name in spec["exports"]}
for entry in bundle["objects"]:
    name = entry["module"]
    assert bound(entry) == authentication["objects"][name]
    assert bound(indexes["objects"]["objects/" + B.module_path(name)]) == bound(entry)

verdict = read(raw / "evidence/verdict.json")
commands = read(raw / "evidence/commands.json")
guard = next(entry for entry in verdict["objects"] if entry["module"] == "E128Expected82f0")
omitted = {"objects/E128Expected82f0.olean": bound(guard)}
rows = {}
for line in (raw / "evidence/original-produced-SHA256SUMS").read_text().splitlines():
    sha, rel = line.split("  ", 1)
    safe(rel)
    assert rel not in rows
    rows[rel] = sha
    if "evidence/" + rel in indexes["receipt"]:
        assert indexes["receipt"]["evidence/" + rel]["sha256"] == sha
    elif rel in indexes["objects"]:
        assert indexes["objects"][rel]["sha256"] == sha
    else:
        assert rel in omitted and omitted[rel]["sha256"] == sha
expected = {rel[len("evidence/"):] for rel in indexes["receipt"] if rel.startswith("evidence/")
            and rel != "evidence/original-produced-SHA256SUMS"}
expected |= {rel for rel in indexes["objects"] if rel.startswith("objects/")}
expected |= set(omitted)
assert set(rows) == expected
for prefix in ("environment/", "source-materialization/"):
    index_name = prefix + "SHA256SUMS"
    rows = {}
    for line in receipt_zip.read(index_name).decode().splitlines():
        sha, rel = line.split("  ", 1)
        safe(rel)
        assert rel not in rows and indexes["receipt"][prefix + rel]["sha256"] == sha
        rows[rel] = sha
    assert set(rows) == {rel[len(prefix):] for rel in indexes["receipt"] if rel.startswith(prefix) and rel != index_name}

profile = {"shard_id": args.shard, "scope": "Conditional assigned leaves only; no full donor assertion",
           "modules": [{"module": entry["module"], **bound(entry),
                        "seconds": {stage["kind"]: commands[stage["command_index"]]["seconds"]
                                    for stage in verdict["stages"] if stage["module"] == entry["module"]},
                        "exported_object_bytes_independently_verified": entry["module"] != "E128Expected82f0",
                        "object_compressed_bytes": indexes["objects"].get("objects/" + B.module_path(entry["module"]), {}).get("compressed_bytes")}
                       for entry in verdict["objects"]],
           "serialized_object_bytes_are_not_peak_memory": True,
           "reserved_guard_object_omitted": omitted}
member_raw = (json.dumps(indexes, indent=2, sort_keys=True) + "\n").encode()
member_gzip = gzip.compress(member_raw, mtime=0)
(D / "member-index.json.gz").write_bytes(member_gzip)
(D / "original-object-manifest.json").write_bytes(object_manifest_raw)
(D / "original-bundle.json").write_bytes((raw / "bundle.json").read_bytes())
receipt = {"status": "AUTHENTICATED_FULL_SHARD_PASS_CONDITIONAL_ONLY",
           "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "run_id": args.run, "run_attempt": args.attempt, "job_id": job["id"], "shard_id": args.shard,
           "activation_head": args.activation, "source_commit": args.source,
           "source_tree": plan["source_tree"], "source_base_commit": plan["source_base_commit"],
           "plan": bind(plan_path.read_bytes()), "request": bind(request_raw),
           "artifacts": zip_bindings, "bundle": bind((raw / "bundle.json").read_bytes()),
           "verdict": bind((raw / "evidence/verdict.json").read_bytes()),
           "named_axioms": verdict["named_axioms"], "objects": bundle["objects"],
           "exact_cell_ids": spec["cell_ids"], "runtime_identity": authentication["runtime_identity"],
           "source_materialization": source, "control_code": controls,
           "member_index_gzip": bind(member_gzip), "decoded_member_index": bind(member_raw),
           "original_object_manifest": bind(object_manifest_raw),
           "authenticator": bind(Path(__file__).read_bytes()),
           "receipt_zip_to_be_archived_byte_for_byte": True,
           "object_zip_independently_streamed_not_extracted": True,
           "object_zip_not_in_receipt_archive": True,
           "reserved_guard_object_bytes_not_exported": omitted,
           "reserved_guard_commands_original_index_and_hash_authenticated": True,
           "full_donor_asserted": False, "registered_stock_verdict": None}
dump(D / "authenticated-receipt.json", receipt)
dump(D / "timing-and-object-profile.json", profile)
dump(D / "activation-binding.json", {"activation_head": args.activation, "source_commit": args.source,
     "source_tree": plan["source_tree"], "active": bind(active_path.read_bytes()),
     "plan": bind(plan_path.read_bytes()), "request": bound(spec["request"]), "control_files": controls})
print(json.dumps({"status": receipt["status"], "run_id": args.run, "shard": args.shard,
                  "leaves": len(spec["cell_ids"]), "strict_and_kernel_modules": len(verdict["objects"]),
                  "named_axiom_targets": len(verdict["named_axioms"]), "exported_objects": len(bundle["objects"]),
                  "receipt_zip_bytes": zip_bindings["receipt"]["bytes"],
                  "object_zip_bytes": zip_bindings["objects"]["bytes"],
                  "receipt": bind((D / "authenticated-receipt.json").read_bytes()),
                  "full_donor_asserted": False}, indent=2))
