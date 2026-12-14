#!/usr/bin/env python3
"""Authenticate a source-bound shard receipt ZIP; object bytes stay in Actions."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
CONTROL = "verification/erdos128/session-46fb/shards/full-d2"
sys.path.insert(0, str(ROOT / "control" / CONTROL))
import bundles as b

RUN = "49250059132"
ATTEMPT = "1"
ACTIVATION = "557df7a130380f9fa441082580f8239fcf2c6bf9"
PLAN = ROOT / "control" / CONTROL / "plans/full-d2.json"
PLAN_SHA256 = "ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4"


def pin_loaded_parsers(plan):
    """Check the actual imported files independently of their own validators."""
    expected = {row["path"]: row for row in plan["harness_files"] + plan["adapter_files"]}
    checked = []
    for name in ("bundles", "common", "schema", "contracts", "run"):
        relative = CONTROL + "/bundles.py" if name == "bundles" else (
            "verification/erdos128/session-46fb/harness/" + name + ".py")
        module = sys.modules.get(name)
        actual_path = Path(getattr(module, "__file__", "")).resolve()
        required_path = (ROOT / "control" / relative).resolve()
        if actual_path != required_path:
            raise ValueError("Actually imported parser path differs: " + name)
        raw = actual_path.read_bytes()
        observed = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                    "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
        if observed != {key: expected[relative][key] for key in ("bytes", "sha256", "git_blob")}:
            raise ValueError("Actually imported parser bytes differ from the frozen plan: " + name)
        checked.append({"module": name, "path": relative, **observed})
    return checked


def extract_archive(archive, dest):
    b.require(not dest.exists(), "Extraction target must be new")
    dest.mkdir(parents=True)
    seen, total = set(), 0
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        b.require(0 < len(infos) <= 20000, "ZIP member count bound")
        for info in infos:
            name = info.filename
            if info.is_dir():
                name = name[:-1]
            b.safe_path(name)
            b.require(name not in seen and not info.flag_bits & 1, "Duplicate or encrypted ZIP member")
            seen.add(name)
            mode = info.external_attr >> 16
            b.require(stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR), "Special ZIP member")
            path = dest.joinpath(*PurePosixPath(name).parts)
            b.require(path.resolve().is_relative_to(dest.resolve()), "Escaping ZIP path")
            if info.is_dir():
                path.mkdir(parents=True, exist_ok=True)
                continue
            b.require(stat.S_IFMT(mode) != stat.S_IFDIR, "Directory mode on file")
            b.require(0 <= info.file_size <= 32 * 1024 * 1024, "ZIP member size bound")
            total += info.file_size
            b.require(total <= 256 * 1024 * 1024, "Expanded ZIP bound")
            raw = z.read(info)
            b.require(len(raw) == info.file_size, "ZIP member byte count differs")
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(raw)
    return {"members": len(infos), "expanded_bytes": total}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--artifact", type=Path, required=True)
    p.add_argument("--metadata", type=Path, required=True)
    p.add_argument("--role", choices=[f"s{i:02d}" for i in range(24)], required=True)
    p.add_argument("--extract", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    plan_raw = PLAN.read_bytes()
    if hashlib.sha256(plan_raw).hexdigest() != PLAN_SHA256:
        raise ValueError("Exact reviewed local plan bytes differ")
    plan = json.loads(plan_raw)
    local_parsers = pin_loaded_parsers(plan)
    b.require(not args.output.exists(), "Authentication output must be new")
    meta = b.read_json(args.metadata)
    expected_name = "e12846fulld2-receipt-" + args.role + "-" + RUN + "-" + ATTEMPT
    b.require(meta["name"] == expected_name and meta["expired"] is False,
              "Wrong artifact role or expiry")
    b.require(str(meta["workflow_run"]["id"]) == RUN and
              meta["workflow_run"]["head_sha"] == ACTIVATION, "Different workflow run/control")
    archive_binding = b.binding(args.artifact)
    b.require(0 < archive_binding["bytes"] < 100000000 and
              meta["size_in_bytes"] == archive_binding["bytes"] and
              meta["digest"] == "sha256:" + archive_binding["sha256"], "Original ZIP identity differs")
    extraction = extract_archive(args.artifact, args.extract)
    receipt = args.extract
    bundle_path = b.file_at(receipt, "bundle.json")
    bundle = b.read_json(bundle_path)
    plan = b.validate_plan(plan)
    spec = b.shard_spec(plan, args.role)
    identity = bundle["identity"]
    b.require(identity["run_id"] == RUN and identity["run_attempt"] == ATTEMPT and
              identity["control_commit"] == ACTIVATION, "Receipt run/attempt/control differs")
    b.require(identity["workspace"] == "/home/runner/work/math-work/math-work", "Unexpected Actions workspace")
    b.require(bundle.get("kind") == "E128_D2_FULL_CHECKED_OBJECT_BUNDLE" and
              bundle["shard_id"] == args.role and bundle["plan"] == b.binding(PLAN) and
              bundle["leaf_ids"] == spec["leaf_ids"], "Bundle plan/coverage differs")
    b.require(bundle["reserved_guard_audit_objects_exported"] is False and
              bundle["whole_domain_binding"] is False and bundle["full_D2_donor_proved"] is False and
              bundle["registered_stock_verdict"] is None, "Bundle must retain conditional shard scope")
    entries = bundle["receipt_files"]
    paths = [x["path"] for x in entries]
    b.require(len(paths) == len(set(paths)) and b.all_files(receipt) ==
              sorted(paths + ["bundle.json", "receipt-SHA256SUMS"]), "Receipt file coverage differs")
    for entry in entries:
        b.require_binding(b.file_at(receipt, entry["path"]), entry)
    index = "".join(b.binding(b.file_at(receipt, name))["sha256"] + "  " + name + "\n"
                    for name in b.all_files(receipt) if name != "receipt-SHA256SUMS")
    b.require(b.file_at(receipt, "receipt-SHA256SUMS").read_bytes() == index.encode(), "Receipt hash index differs")
    b.require_binding(b.file_at(receipt, "plan.json"), b.binding(PLAN))
    for entry in plan["harness_files"] + plan["adapter_files"]:
        b.require_binding(b.file_at(receipt, "control/" + entry["path"]), entry)
    checked = b.authenticate_proof(receipt / "evidence", plan, spec, identity)
    b.require(checked == bundle["authentication"], "Raw proof authentication differs")
    env = b.authenticate_environment(receipt / "environment", b.read_json(receipt / "evidence/runtime.json"))
    b.require(env == bundle["environment_authentication"], "Runtime authentication differs")
    source = b.authenticate_materialization(receipt / "source-materialization", plan, identity)
    b.require(source == bundle["source_materialization"], "Source authentication differs")
    b.require([x["module"] for x in bundle["objects"]] == spec["exports"], "Object binding coverage differs")
    for row in bundle["objects"]:
        b.require(b.bound(row) == checked["objects"][row["module"]], "Object digest lacks matching strict/kernel receipt")
    b.require(checked["strict_compile_kernel_pairs"] == 68 and checked["named_axiom_targets"] == 404,
              "Exact shard gate counts differ")
    report = {"schema_version": 1, "status": "SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED",
              "created_utc": datetime.now(timezone.utc).isoformat(), "identity": identity,
              "shard_id": args.role, "leaf_ids": spec["leaf_ids"], "leaves": len(spec["leaf_ids"]),
              "artifact": meta, "original_zip": archive_binding, "metadata": b.binding(args.metadata),
              "extraction": extraction, "receipt_files_rehashed": len(entries),
              "plan": b.binding(PLAN), "bundle": b.binding(bundle_path),
              "strict_proof_authentication": checked, "environment_authentication": env,
              "source_materialization_authentication": source, "local_auditor": b.binding(Path(__file__)),
              "auditor_bundles": b.binding(Path(b.__file__)),
              "actually_imported_parsers_match_frozen_plan": local_parsers,
              "object_body_reauthentication_performed_locally": False,
              "object_body_reauthentication_deferred_to_same_run_final_assembly": True,
              "original_D2_donor_proved": False, "full_Erdos128_proved": False,
              "registered_stock_verdict": None}
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "shard": args.role,
                      "receipt_files": len(entries), "leaves": report["leaves"],
                      "strict_compile_kernel_pairs": checked["strict_compile_kernel_pairs"],
                      "named_axiom_targets": checked["named_axiom_targets"],
                      "report": b.binding(args.output)}, sort_keys=True))


if __name__ == "__main__":
    main()
