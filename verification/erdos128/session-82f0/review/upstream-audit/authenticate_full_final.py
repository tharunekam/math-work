#!/usr/bin/env python3
"""Authenticate actual full-D1 assembly against all independently streamed shards.

This audits the support donor and four source rows only. It does not create a
registered stock verdict or assert the remaining E128 theorem.
"""
from pathlib import Path
import argparse
import datetime
import gzip
import hashlib
import json
import stat
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--directory", required=True)
parser.add_argument("--repository", required=True)
parser.add_argument("--shards", required=True)
parser.add_argument("--run", type=int, required=True)
parser.add_argument("--activation", required=True)
parser.add_argument("--source", required=True)
parser.add_argument("--attempt", type=int, default=1)
args = parser.parse_args()
D, R, SH = Path(args.directory).resolve(), Path(args.repository).resolve(), Path(args.shards).resolve()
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


for parent, names in ((H, ["common.py", "pins.json", "run.py", "prepare.py"]),
                      (M, ["materialize.py", "request.json", "commit-payload.txt"]),
                      (S, sorted(path.name for path in S.glob("*.py")))):
    for name in names:
        path = parent / name
        assert path.read_bytes() == show(args.activation, str(path.relative_to(R)))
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
identity = {"run_id": str(args.run), "run_attempt": str(args.attempt),
            "control_commit": args.activation, "workspace": "/home/runner/work/math-work/math-work"}
jobs = read(D / "github-jobs.json")["jobs"]
assert {job["name"] for job in jobs} == {"assembly"} | {"shards (" + shard["id"] + ")" for shard in plan["shards"]}
assert all(job["run_id"] == args.run and job["status"] == "completed" and job["conclusion"] == "success" for job in jobs)
artifacts = read(D / "github-artifacts.json")["artifacts"]

# Reauthenticate every preserved raw receipt against its independently streamed
# object index and exact prior audit. No object ZIP needs to be extracted/re-read.
canonical, shard_audits, runtime_key, shard_zip_indexes = {}, {}, None, {}
observed_shard_pairs = 0
observed_shard_named_targets = 0
for shard in plan["shards"]:
    role = shard["id"]
    directory = SH / role
    audit_raw = (directory / "authenticated-receipt.json").read_bytes()
    audit = json.loads(audit_raw)
    assert bind((directory / "authenticate_full_shard.py").read_bytes()) == audit["authenticator"]
    assert audit["status"] == "AUTHENTICATED_FULL_SHARD_PASS_CONDITIONAL_ONLY"
    assert audit["run_id"] == args.run and audit["run_attempt"] == args.attempt
    assert audit["activation_head"] == args.activation and audit["source_commit"] == args.source
    assert audit["plan"] == bind(plan_path.read_bytes()) and audit["exact_cell_ids"] == shard["cell_ids"]
    assert not audit["full_donor_asserted"] and audit["registered_stock_verdict"] is None
    compressed = (directory / "member-index.json.gz").read_bytes()
    assert bind(compressed) == audit["member_index_gzip"]
    member_raw = gzip.decompress(compressed)
    assert bind(member_raw) == audit["decoded_member_index"]
    member_index = json.loads(member_raw)
    receipt_path = directory / "receipt.zip"
    assert receipt_path.stat().st_size == audit["artifacts"]["receipt"]["bytes"]
    sha = hashlib.sha256()
    with receipt_path.open("rb") as stream:
        while chunk := stream.read(1_048_576):
            sha.update(chunk)
    assert sha.hexdigest() == audit["artifacts"]["receipt"]["sha256"]
    with zipfile.ZipFile(receipt_path) as archive:
        bundle_raw = archive.read("bundle.json")
        assert bind(bundle_raw) == audit["bundle"]
        bundle = json.loads(bundle_raw)
        assert bundle["identity"] == identity and bundle["shard_id"] == role
        assert bundle["objects"] == audit["objects"]
        assert bind(archive.read("evidence/verdict.json")) == audit["verdict"]
        assert archive.read("evidence/request.json") == show(args.activation, shard["request"]["path"])
        assert archive.read("bundle.json") == (directory / "original-bundle.json").read_bytes()
    assert [entry["module"] for entry in audit["objects"]] == shard["exports"]
    observed_shard_pairs += len(audit["objects"]) + 1
    observed_shard_named_targets += len(audit["named_axioms"])
    assert set(member_index["objects"]) == {"manifest.json"} | {"objects/" + B.module_path(name) for name in shard["exports"]}
    for entry in audit["objects"]:
        name = entry["module"]
        assert bound(entry) == bound(member_index["objects"]["objects/" + B.module_path(name)])
        if name in canonical:
            assert canonical[name] == bound(entry)
        canonical[name] = bound(entry)
    assert runtime_key is None or runtime_key == audit["runtime_identity"]
    runtime_key = audit["runtime_identity"]
    shard_audits[role] = {"audit": bind(audit_raw), "bundle": audit["bundle"],
                          "artifacts": audit["artifacts"], "cell_ids": shard["cell_ids"]}
    shard_zip_indexes[role] = member_index
assert sorted(canonical) == plan["assembly"]["imported_modules"] and len(canonical) == 1707
assert observed_shard_pairs == 1918 and observed_shard_named_targets == 5130

archives, indexes, zip_bindings = {}, {}, {}
for role in ("receipt", "objects"):
    name = "e12882full-final-" + role + "-" + str(args.run) + "-" + str(args.attempt)
    matches = [a for a in artifacts if a["name"] == name]
    assert len(matches) == 1
    metadata = matches[0]
    assert not metadata["expired"] and metadata["workflow_run"]["id"] == args.run
    assert metadata["workflow_run"]["head_sha"] == args.activation and 0 < metadata["size_in_bytes"] < 100_000_000
    path = D / (role + ".zip")
    assert path.is_file() and not path.is_symlink() and path.stat().st_size == metadata["size_in_bytes"]
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1_048_576):
            sha.update(chunk)
    assert metadata["digest"] == "sha256:" + sha.hexdigest()
    archive, members, seen, total = zipfile.ZipFile(path), {}, set(), 0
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
        h = hashlib.sha256()
        gb = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
        count = 0
        with archive.open(info) as stream:
            while chunk := stream.read(1_048_576):
                h.update(chunk); gb.update(chunk); count += len(chunk)
        assert count == info.file_size
        members[rel] = {"bytes": count, "sha256": h.hexdigest(), "git_blob": gb.hexdigest(),
                        "compressed_bytes": info.compress_size}
    archives[role], indexes[role] = archive, members
    zip_bindings[role] = {"artifact_id": metadata["id"], "artifact_name": name,
                          "bytes": path.stat().st_size, "sha256": sha.hexdigest(),
                          "member_count": len(members), "expanded_bytes": total}

raw = D / "raw"
assert not raw.exists() or not any(raw.iterdir())
assert zip_bindings["receipt"]["expanded_bytes"] < 80_000_000
for rel, entry in indexes["receipt"].items():
    assert not rel.endswith(".olean")
    path = raw / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(archives["receipt"].read(rel))
    assert bind(path.read_bytes()) == bound(entry)
receipt_manifest = read(raw / "receipt-manifest.json")
assert receipt_manifest["kind"] == "E128_FULL_D1_FINAL_RAW_RECEIPT"
assert receipt_manifest["compiled_objects_included"] is False and receipt_manifest["registered_stock_verdict"] is None
assert len(receipt_manifest["files"]) + 1 == len(indexes["receipt"])
assert {entry["path"] for entry in receipt_manifest["files"]} | {"receipt-manifest.json"} == set(indexes["receipt"])
for entry in receipt_manifest["files"]:
    assert bound(indexes["receipt"][entry["path"]]) == bound(entry)

spec = plan["assembly"]
request_raw = (raw / "proof/request.json").read_bytes()
assert request_raw == show(args.activation, spec["request"]["path"])
assert bind(request_raw) == bound(spec["request"])
request = json.loads(request_raw)
names = B.validate_request(plan, spec, request, assembly=True)
assert len(names) == 58 and request["contract"]["sha256"] == "402cacccfc863f5278b14977a5157e869cfe9277ad40282c981fb122a1875cbc"
runtime = read(raw / "proof/runtime.json")
assert (raw / "proof/runtime.json").read_bytes() == (raw / "environment/runtime.json").read_bytes()
B.authenticate_environment(raw / "environment", runtime)
assert B.runtime_identity(runtime) == runtime_key
source_auth = B.authenticate_materialization(raw / "source-materialization", plan, identity)
verdict_raw = (raw / "proof/verdict.json").read_bytes()
verdict = json.loads(verdict_raw)
assert verdict["status"] == "passed" and verdict["full_donor_asserted"] is True
assert verdict["whole_domain_binding"] is True and verdict["registered_stock_verdict"] is None
assert verdict["identity"] == identity and verdict["source_commit"] == args.source
assert verdict["plan"] == bind(plan_path.read_bytes()) and verdict["request"] == bind(request_raw)
assert verdict["runtime"] == bind((raw / "proof/runtime.json").read_bytes())
assert verdict["source_materialization"] == source_auth
imports = read(raw / "proof/import-authentication.json")
assert imports == verdict["imports"] and imports["identity"] == identity
assert imports["plan"] == bind(plan_path.read_bytes()) and imports["runtime_identity"] == runtime_key
assert imports["cell_ids"] == plan["expected_cell_ids"] and imports["whole_domain_binding"] is False
assert {entry["module"]: bound(entry) for entry in imports["objects"]} == canonical
assert imports["serialized_imported_object_bytes"] == sum(e["bytes"] for e in canonical.values())
assert imports["serialized_common_object_bytes"] == sum(canonical[n]["bytes"] for n in plan["common_modules"])
assert imports["serialized_leaf_object_bytes"] == sum(e["bytes"] for n, e in canonical.items() if n not in plan["common_modules"])
assert imports["serialized_object_bytes_are_not_peak_memory_measurements"] is True
assert [entry["shard_id"] for entry in imports["shards"]] == [shard["id"] for shard in plan["shards"]]
for shard, entry in zip(plan["shards"], imports["shards"]):
    role = shard["id"]
    assert entry == {"shard_id": role, "bundle": shard_audits[role]["bundle"], "cell_ids": shard["cell_ids"]}
    assert (raw / ("imported-bundles/" + role + ".json")).read_bytes() == (SH / role / "original-bundle.json").read_bytes()

commands, streams, labels = B.raw_commands(raw / "proof")
build = Path(identity["workspace"]) / "e128-final-proof/objects"
repository = Path(identity["workspace"]) / "control"
new_names = names + ["E128Expected82f0"]
sources = request["modules"] + request.get("data", [])
expected_labels = ["compiler-version", "control-commit", "source-commit"]
expected_labels += [f"source-{i:03d}" for i in range(len(sources))]
expected_labels += [prefix + n for n in new_names for prefix in ("compile-", "kernel-")]
expected_labels += ["named-axioms"]
assert [command["label"] for command in commands] == expected_labels
B.check_command(commands[0], [runtime["compiler"], "--version"], build, 1800)
assert runtime["compiler_version"] == streams[0][0].decode().strip()
for label, argv, value in (("control-commit", ["git", "rev-parse", "HEAD"], args.activation),
                           ("source-commit", ["git", "rev-parse", args.source + "^{commit}"], args.source)):
    index = labels[label]
    B.check_command(commands[index], argv, repository, 1800)
    assert streams[index][0].decode().strip() == value
assert len(verdict["sources"]) == len(sources)
for i, (entry, snapshot) in enumerate(zip(sources, verdict["sources"])):
    assert entry["path"] == snapshot["path"] and bound(entry) == bound(snapshot)
    source = show(args.source, entry["path"])
    assert bind(source) == bound(entry) and (raw / "proof" / snapshot["snapshot"]).read_bytes() == source
    index = labels[f"source-{i:03d}"]
    B.check_command(commands[index], ["git", "show", args.source + ":" + entry["path"]], repository, 60)
    assert streams[index][0] == source
assert verdict["contract"] == {"module": "E128Expected82f0", **bound(request["contract"])}
assert (raw / "proof/objects/E128Expected82f0.lean").read_bytes() == request["contract"]["content"].encode()
assert [(s["kind"], s["module"]) for s in verdict["stages"]] == [(kind, n) for n in new_names for kind in ("strict_compile", "fresh_kernel")]
assert [entry["module"] for entry in verdict["objects"]] == new_names
for stage in verdict["stages"]:
    name, index = stage["module"], stage["command_index"]
    assert stage["exit"] == 0
    if stage["kind"] == "strict_compile":
        argv = [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", B.module_path(name), B.module_path(name, ".lean")]
        timeout, label = request["compile_timeout_seconds"], "compile-"
        assert not B.DIAGNOSTIC.search(b"".join(streams[index]))
    else:
        argv = [runtime["checker"], "--verbose", name]
        timeout, label = request["kernel_timeout_seconds"], "kernel-"
    B.check_command(commands[index], argv, build, timeout)
    assert commands[index]["label"] == label + name
object_manifest_raw = archives["objects"].read("manifest.json")
object_manifest = json.loads(object_manifest_raw)
assert object_manifest == {"kind": "E128_FULL_D1_NEW_FINAL_OBJECTS", "identity": identity,
                          "source_commit": args.source, "verdict": bind(verdict_raw), "objects": verdict["objects"],
                          "imported_leaf_or_foundation_objects_reexported": False,
                          "original_imports_retained_as_exact_shard_artifacts": True}
assert set(indexes["objects"]) == {"manifest.json"} | {"objects/" + B.module_path(n) for n in new_names}
for entry in verdict["objects"]:
    assert bound(indexes["objects"]["objects/" + B.module_path(entry["module"])]) == bound(entry)
targets = request["theorems"] + ["E128Expected82f0.exact_type"]
assert len(targets) == 6
audit_source = "".join("import " + n + "\n" for n in plan["assembly"]["imported_modules"] + new_names)
audit_source += "\n".join("#print axioms " + n for n in targets) + "\n"
assert bind(audit_source.encode()) == verdict["audit_source"]
assert (raw / "proof/objects/E128AxiomAudit82f0.lean").read_bytes() == audit_source.encode()
index = labels["named-axioms"]
B.check_command(commands[index], [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "E128AxiomAudit82f0.lean"], build, request["compile_timeout_seconds"])
B.check_axioms(b"".join(streams[index]), targets, verdict["named_axioms"])

produced = {}
for line in (raw / "proof/original-produced-SHA256SUMS").read_text().splitlines():
    sha, rel = line.split("  ", 1)
    safe(rel)
    assert rel not in produced
    produced[rel] = sha
    if "proof/" + rel in indexes["receipt"]:
        assert indexes["receipt"]["proof/" + rel]["sha256"] == sha
    elif rel in indexes["objects"]:
        assert indexes["objects"][rel]["sha256"] == sha
    else:
        matches = [n for n in canonical if rel == "objects/" + B.module_path(n)]
        assert len(matches) == 1 and canonical[matches[0]]["sha256"] == sha
expected = {rel[len("proof/"):] for rel in indexes["receipt"] if rel.startswith("proof/") and rel != "proof/original-produced-SHA256SUMS"}
expected |= {"objects/" + B.module_path(n) for n in list(canonical) + new_names}
assert set(produced) == expected
for prefix in ("environment/", "source-materialization/"):
    index_name = prefix + "original-produced-SHA256SUMS"
    rows = {}
    for line in archives["receipt"].read(index_name).decode().splitlines():
        sha, rel = line.split("  ", 1); safe(rel)
        assert rel not in rows and indexes["receipt"][prefix + rel]["sha256"] == sha
        rows[rel] = sha
    assert set(rows) == {rel[len(prefix):] for rel in indexes["receipt"] if rel.startswith(prefix) and rel != index_name}

artifact_index = read(raw / "artifact-index.json")
assert artifact_index["identity"] == identity and artifact_index["repository"] == "tharunekam/math-work"
assert artifact_index["run"]["id"] == args.run and artifact_index["run"]["head_sha"] == args.activation
assert set(artifact_index["artifacts"]) == {part + "-" + role for role in shard_audits for part in ("receipt", "objects")}
for key, metadata in artifact_index["artifacts"].items():
    part, role = key.split("-", 1)
    expected = shard_audits[role]["artifacts"][part]
    assert metadata["id"] == expected["artifact_id"] and metadata["name"] == expected["artifact_name"]
    assert metadata["size_in_bytes"] == expected["bytes"] and metadata["digest"] == "sha256:" + expected["sha256"]
download = read(raw / "download-report.json")
assert download["identity"] == identity and download["original_zip_digests_matched"] is True
assert len(download["artifacts"]) == 32
expected_download_ids = {metadata["id"] for metadata in artifact_index["artifacts"].values()}
assert len(expected_download_ids) == 32
assert {entry["artifact_id"] for entry in download["artifacts"]} == expected_download_ids
for item in download["artifacts"]:
    matches = [(role, part) for role, audit in shard_audits.items() for part, data in audit["artifacts"].items() if data["artifact_id"] == item["artifact_id"]]
    assert len(matches) == 1
    role, part = matches[0]
    expected = shard_audits[role]["artifacts"][part]
    assert item["zip_sha256"] == expected["sha256"] and item["zip_bytes"] == expected["bytes"] and item["original_zip_digest_matched"] is True
    assert {x["path"]: {k: x[k] for k in ("bytes", "sha256")} for x in item["members"]} == {
        name: {k: value[k] for k in ("bytes", "sha256")} for name, value in shard_zip_indexes[role][part].items()}

member_raw = (json.dumps(indexes, indent=2, sort_keys=True) + "\n").encode()
member_gzip = gzip.compress(member_raw, mtime=0)
(D / "member-index.json.gz").write_bytes(member_gzip)
(D / "original-object-manifest.json").write_bytes(object_manifest_raw)
receipt = {"status": "AUTHENTICATED_FULL_D1_DONOR_AND_FOUR_ROWS_PASS",
           "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "run_id": args.run, "run_attempt": args.attempt, "activation_head": args.activation,
           "source_commit": args.source, "source_tree": plan["source_tree"], "source_base_commit": plan["source_base_commit"],
           "plan": bind(plan_path.read_bytes()), "request": bind(request_raw), "verdict": bind(verdict_raw),
           "artifacts": zip_bindings, "shards": shard_audits,
           "exact_imported_source_objects": len(canonical), "exact_leaf_count": 1694,
           "new_final_compile_and_kernel_pairs": len(new_names),
           "total_compile_and_kernel_pairs": observed_shard_pairs + len(new_names),
           "final_named_axioms": verdict["named_axioms"],
           "total_named_axiom_targets": observed_shard_named_targets + len(verdict["named_axioms"]),
           "source_materialization": source_auth, "runtime_identity": runtime_key,
           "member_index_gzip": bind(member_gzip), "decoded_member_index": bind(member_raw),
           "original_object_manifest": bind(object_manifest_raw), "authenticator": bind(Path(__file__).read_bytes()),
           "all_shard_exported_object_bytes_independently_streamed": True,
           "all_new_final_object_bytes_independently_streamed": True,
           "hosted_postcompile_import_rehash_passed": True,
           "imported_objects_not_reexported_by_final_artifact": True,
           "source_guard_sha256": request["contract"]["sha256"],
           "full_donor_asserted": True, "registered_stock_verdict": None,
           "scope": "Original SparseOn true (ImageRegion3) at2/5 and original support rows2/3/5/6. All original branch conditions discharged; no assumed core/certificate/donor or stronger independent-set bound. The distinct registered E128 target remains outside this result."}
profile = {"modules": [{"module": entry["module"], **bound(entry),
                         "seconds": {stage["kind"]: commands[stage["command_index"]]["seconds"] for stage in verdict["stages"] if stage["module"] == entry["module"]},
                         "object_compressed_bytes": indexes["objects"]["objects/" + B.module_path(entry["module"])]["compressed_bytes"]}
                        for entry in verdict["objects"]],
           "serialized_imported_object_bytes": imports["serialized_imported_object_bytes"],
           "serialized_common_object_bytes": imports["serialized_common_object_bytes"],
           "serialized_leaf_object_bytes": imports["serialized_leaf_object_bytes"],
           "serialized_object_bytes_are_not_peak_memory_measurements": True}
dump(D / "authenticated-receipt.json", receipt)
dump(D / "timing-and-object-profile.json", profile)
print(json.dumps({"status": receipt["status"], "run_id": args.run, "source_commit": args.source,
                  "verdict": receipt["verdict"], "receipt": bind((D / "authenticated-receipt.json").read_bytes()),
                  "full_donor_asserted": True, "registered_stock_verdict": None}, indent=2))
