#!/usr/bin/env python3
"""Prepare an additive, manifest-bound bridge repair and real result archive."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import base64
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PREFIX = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189"
WORKFLOW = ".github/workflows/c3333-independent-bridges.yml"


def meta(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def encoded(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()


def frozen(folder, expected):
    root = ROOT / folder
    raw = (root / "MANIFEST.json").read_bytes()
    assert meta(raw)["sha256"] == expected
    obj = json.loads(raw)
    result = {}
    for row in obj.get("files", obj.get("payload_files", [])):
        name = row["path"]
        if name.startswith(folder + "/"):
            name = name[len(folder) + 1:]
        rel = PurePosixPath(name)
        assert not rel.is_absolute() and ".." not in rel.parts
        path = root / name
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert len(data) == row["bytes"] and meta(data)["sha256"] == row["sha256"]
        result[name] = data
    assert result
    result["MANIFEST.json"] = raw
    actual = {str(p.relative_to(root)) for p in root.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
    assert actual == set(result), (folder, actual ^ set(result))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", type=int, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--parent", required=True)
    parser.add_argument("--repair", action="append", default=[], help="Frozen packet folder=manifest SHA256")
    parser.add_argument("--extra", action="append", default=[], help="Additional local review file")
    parser.add_argument("--prior-run", type=int, default=47255646826)
    args = parser.parse_args()
    assert args.version >= 2 and re.fullmatch(r"[0-9a-f]{40}", args.parent)
    assert re.fullmatch(r"[0-9a-f]{64}", args.manifest_sha256)
    packet = f"hosted-lean-bridges-v{args.version}"
    out = ROOT / f"bridge-update-v{args.version}"
    transport = ROOT / f"bridge-update-transport-v{args.version}"
    assert not out.exists() and not transport.exists(), "Refusing to overwrite a sealed update"
    payload = {}

    def add(path, data):
        assert path not in payload
        p = PurePosixPath(path)
        assert not p.is_absolute() and ".." not in p.parts
        if not path.endswith((".zip", ".gz")):
            text = data.decode("utf-8")
            assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}", text), path
        payload[path] = data

    files = frozen(packet, args.manifest_sha256)
    for name, data in files.items():
        add(PREFIX + "/" + packet + "/" + name, data)
    add(WORKFLOW, files["replay.yml"])
    request = json.loads(files["helper-request.json"])
    assert len(request["modules"]) == 12
    assert sum(len(m["declarations"]) for m in request["modules"]) == 189
    update_prefix = PREFIX + f"/updates/bridges-v{args.version}"
    for folder in ("bridge-observations", "w09-integration-review", "publication-followthrough/mo341854-equivalence-closure"):
        for path in sorted((ROOT / folder).rglob("*")):
            if path.is_file() and "__pycache__" not in path.parts:
                assert not path.is_symlink()
                add(update_prefix + "/" + folder + "/" + str(path.relative_to(ROOT / folder)), path.read_bytes())
    repairs = args.repair or ["c3333-concrete-encoding-review-v2=ee650e9eef4250c3de4858256824b44da9ef04587dc5967d8f99e499a9be98b7"]
    repair_metadata = []
    for spec in repairs:
        folder, expected_hash = spec.split("=", 1)
        assert re.fullmatch(r"c3333-[a-z0-9-]+", folder)
        assert re.fullmatch(r"[0-9a-f]{64}", expected_hash)
        repair_files = frozen(folder, expected_hash)
        for name, data in repair_files.items():
            add(update_prefix + "/repairs/" + folder + "/" + name, data)
        repair_metadata.append({"folder": folder, "manifest_sha256": expected_hash})
    for name in ("supplemental-readback.json", "bridge-v2-readback.json", "w10-effective-merge-preflight.json", "integration-pr-created.json", "recover_hosted_receipt.py", "verify_bridge_artifact.py", "prepare_bridge_update.py", "transport-cache-cleanup.json"):
        add(update_prefix + "/" + name, (ROOT / name).read_bytes())
    for name in args.extra:
        path = PurePosixPath(name)
        assert not path.is_absolute() and ".." not in path.parts
        assert (ROOT / name).is_file() and not (ROOT / name).is_symlink()
        add(update_prefix + "/" + name, (ROOT / name).read_bytes())
    failure = json.loads((ROOT / "bridge-observations/47252792334/recovered/research-helper-receipt.json").read_bytes())
    merge = json.loads((ROOT / "w09-integration-review/merge-readback.json").read_bytes())
    assert failure["helper_check_passed"] is False and failure["evidence_commit"] == "35220c9273e885bfc4b464d3c82ddd8a871c9ae4"
    assert merge["merged"] is True and merge["all_13_expected_blobs_verified"] is True
    status = {
        "recorded_at": datetime.now(timezone.utc).isoformat(), "parent_expected": args.parent,
        "kind": "actual_error_repair_and_worker_integration_archive",
        "prior_run": {"id": 47252792334, "conclusion": "failure", "failed_module": "ConcreteCatalog35Review",
                      "receipt_sha256": "546291bbfb8bf779e4a6c478c0b67fd99a6af5dbae9a1931ac50915b72e39996"},
        "repair": "Remove two redundant dsimp steps and split only the two finite quadrant tags in three ID proofs; all eleven statements and definitions are unchanged.",
        "diagnostics": "Continue independent modules after errors, skip blocked dependencies, audit only genuinely compiled modules on partial failure, and require the complete twelve-module audit for success.",
        "new_request": {"packet": packet, "manifest_sha256": args.manifest_sha256,
                        "modules": 12, "theorem_reports": 189, "hosted_execution_observed": False},
        "w09_integration": {"pr": 60, "merged": True, "merge_commit": merge["merge_commit"],
                            "all_13_blobs_read_back": True, "upstream_merge_claimed": False},
        "w10_integration_pr": 76, "official_checked_for_a214294": False,
        "full_root_accepted": False, "publication_ready": False,
    }
    if args.version >= 3:
        prior_folder = ROOT / "bridge-observations" / str(args.prior_run)
        second_bytes = (prior_folder / "recovered/research-helper-receipt.json").read_bytes()
        second = json.loads(second_bytes)
        artifact = json.loads((prior_folder / "artifact-integrity.json").read_bytes())
        prior_run = json.loads((prior_folder / "run.json").read_bytes())
        assert second["helper_check_passed"] is False
        assert prior_run["id"] == artifact["run_id"] == args.prior_run
        assert second["evidence_commit"] == prior_run["head_sha"] == artifact["commit"]
        assert meta(second_bytes)["sha256"] == artifact["raw_receipt_sha256"]
        actual_artifact = (prior_folder / "artifact.zip").read_bytes()
        assert meta(actual_artifact)["sha256"] == artifact["zip_sha256"]
        assert len(actual_artifact) == artifact["zip_bytes"]
        assert artifact["integrity_passed"] is True and artifact["hosted_helper_check_passed"] is False
        status["prior_run"] = {"id": args.prior_run, "conclusion": "failure", "receipt_sha256": artifact["raw_receipt_sha256"],
                               "compiled_modules": sum(x["kernel_compile_success"] is True for x in second["compile_ledger"]["modules"]),
                               "axiom_reports": artifact["axiom_report_count"],
                               "failed_modules": artifact["failed_modules"], "skipped_modules": artifact["skipped_modules"],
                               "artifact_id": artifact["artifact_id"], "artifact_sha256": artifact["zip_sha256"]}
        status["repair"] = "Local repairs driven by actual unsuccessful compiler executions; all theorem statements and exact finite mathematical data retained. Successful source bytes stay unchanged. No new success claimed before real execution."
        status["repair_packets"] = repair_metadata
        status["diagnostics"] = "Unchanged strict complete twelve-module/189-report acceptance and time bounds; partial audits remain false. Optional bounded resource-event snapshots are diagnostic metadata only."
        status["mo341854_input_equivalence"] = {"same": 13, "different": 0, "unknown": 0,
            "compared_pin": "45583739b5a48476aafa12295eb4ffdca4394523", "raw_prior_baseline_independently_verified": True,
            "new_official_execution_asserted": False}
        status["observer_correction"] = "The initial local receipt assessment used a wrong audit-module label. Corrected expected-identity.json and receipt-readback.json use A214294IndependentHelperAudit. Raw hosted receipt unchanged; both assessments fail."
    add(update_prefix + "/STATUS.json", encoded(status))
    manifest = {"created_at": status["recorded_at"], "parent_expected": args.parent,
                "files": [{"path": p, **meta(d)} for p, d in sorted(payload.items())],
                "workflow_replacement_only": WORKFLOW, "all_other_paths_new": True}
    manifest_path = update_prefix + "/MANIFEST.json"
    add(manifest_path, encoded(manifest))
    out.mkdir()
    transport.mkdir()
    entries, expected, blobs = [], [], []
    for path, data in sorted(payload.items()):
        target = out / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        metadata = meta(data)
        if path.endswith((".zip", ".gz")):
            encoded_data = base64.b64encode(data).decode("ascii")
            binary_chunks = []
            for i, offset in enumerate(range(0, len(encoded_data), 500000)):
                name = metadata["git_blob"] + f"-{i:03d}.base64"
                (transport / name).write_text(encoded_data[offset:offset + 500000])
                binary_chunks.append(name)
            blobs.append({"path": path, **metadata, "chunks": binary_chunks})
        else:
            entries.append({"path": path, "mode": "100644", "type": "blob", "content": data.decode()})
        expected.append({"path": path, "mode": "100644", "type": "blob", **metadata})
    text = json.dumps(entries, ensure_ascii=False)
    chunks = []
    for i, offset in enumerate(range(0, len(text), 500000)):
        name = f"tree-text-{i:03d}.jsonpart"
        (transport / name).write_text(text[offset:offset + 500000])
        chunks.append(name)
    index = {"parent_expected": args.parent, "entries": len(expected), "text_entries": len(entries), "text_chunks": chunks, "blobs": blobs,
             "bytes": sum(r["bytes"] for r in expected), "manifest_sha256": meta(payload[manifest_path])["sha256"],
             "packet_manifest_sha256": args.manifest_sha256, "workflow_replacement_only": WORKFLOW}
    (transport / "index.json").write_bytes(encoded(index))
    (transport / "readback-expected.json").write_bytes(encoded(expected))
    print(json.dumps(index, indent=2))


if __name__ == "__main__":
    main()
