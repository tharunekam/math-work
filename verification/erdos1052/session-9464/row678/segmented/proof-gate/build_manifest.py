#!/usr/bin/env python3
"""Bind already committed full-cursor row678 sources to a separate proof gate.

This preparation step never runs Lean or generates cursor/segment proof
implementations. It copies the independently authored literal contract and
adds only the complete named-axiom audit commands. Commit all outputs before
activating the separately reviewed proof workflow.
"""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

SESSION = "sess-20261214-0558-9464"
SCOPE = "h3_sixholes3593_row678_stream_9464"
PREFIX = "verification/erdos1052/session-9464/row678/segmented/proof-gate"
CLAIM_PATH = "verification/erdos1052/session-9464/row678/claim.json"
CLAIM_COMMIT = "86482ed4a58dd5f1f0e4da50f2a71788e78d0373"
CLAIM_SHA = "aa4f73aced340f1f4a08f3ff0bd2a2b57a831da543a7793d116a52b2cd168c80"
TEMPLATE_PATH = "verification/erdos1052/session-9464/row678/segmented/review/Row678Contract.lean"
TEMPLATE_SHA = "3666d77c7e95f93ad6a507b9b3caa6dd63aaa375c39ab25f58da871bfdfb43e0"
ROW_MODULE = "E1052Session9464.Row678.Segmented"
HISTORICAL = "8bb9f8242ea40b4aad37bc471d86e4b1268202b0"
DEPENDENCY_SOURCE_COMMIT = "c503ad715c581280379e25beb50f8b550babb3c8"
POLICY = {
    "lean_heap_mib": 2800, "rss_limit_mib": 3500, "rss_poll_seconds": 0.05,
    "lean_num_threads": 1, "command_timeout_seconds": 300,
    "job_budget_seconds": 1000, "host_headroom_mib": 512,
}
DEPENDENCIES = [
    ("PureNumericDefault", "lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean",
     "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
     "61fa3e91347285df3e135ed9ecc204f34b9a0f56"),
    ("lemmas.H3ResidualF2f3.Composition", "lemmas/H3ResidualF2f3/Composition.lean",
     "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
     DEPENDENCY_SOURCE_COMMIT),
    ("lemmas.H3SegmentedF2f3.Adapter", "lemmas/H3SegmentedF2f3/Adapter.lean",
     "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
     DEPENDENCY_SOURCE_COMMIT),
]
DEPENDENCY_AXIOMS = [
    "H3ResidualF2f3." + name for name in (
        "residual_singleton", "child_splice", "decode_succ", "advance_preserves_residual",
        "compose_segments", "decode_of_advance", "decode_of_segment_and_residual",
        "run_of_residual", "run_of_advance", "test_of_residual", "test_of_advance")
] + [
    "H3SegmentedF2f3." + name for name in (
        "cachedAdvance_eq", "checkSegment_sound", "checkSegment_preserves_residual")
]
UPSTREAM_REFERENCE = json.loads("{\"scope\":\"Reference pins only. This Init-only verification loads no Mathlib or formal-conjectures modules and produces no upstream stock verdict.\",\"repository\":\"lefttosolve2/open-math-agents\",\"commit\":\"62fc64605898eacb8264dc57eba0692d4f820949\",\"catalog_blob\":\"10e6e697b302cac7a54d10e514cf5295230a034a\",\"formal_conjectures_repository\":\"google-deepmind/formal-conjectures\",\"formal_conjectures_commit\":\"9097e2f90e66d2f6244209cb1c07f7120d17ec53\",\"lean_toolchain\":\"leanprover/lean4:v4.33.1\",\"lean_toolchain_blob\":\"a8afa7d1b02d96f0671eba854a8dc4b416beb473\",\"lean_toolchain_sha256\":\"3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71\",\"lake_manifest_blob\":\"fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6\",\"lake_manifest_sha256\":\"c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9\",\"mathlib_commit\":\"0df444a360eaa60ab8c11dca51a86af692955474\"}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binding(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
    }


def safe_path(path):
    require(type(path) is str and
            re.fullmatch(r"[A-Za-z0-9_./-]+", path) is not None and
            not PurePosixPath(path).is_absolute() and
            ".." not in PurePosixPath(path).parts, "Unsafe repository path")
    return path


def committed(repository, head, path):
    safe_path(path)
    require(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "Exact commit required")
    fields = subprocess.check_output(
        ["git", "-C", str(repository), "ls-tree", head, "--", path],
        timeout=30, text=True).split()
    raw = subprocess.check_output(
        ["git", "-C", str(repository), "show", head + ":" + path], timeout=30)
    value = binding(raw)
    require(len(fields) == 4 and fields[:2] == ["100644", "blob"] and
            fields[2] == value["git_blob"] and fields[3] == path,
            "Committed regular file required: " + path)
    return raw, {"repo_path": path, "origin_commit": head, **value}


def original_contract_axioms(count):
    return DEPENDENCY_AXIOMS + [
        ROW_MODULE + ".initial", ROW_MODULE + ".cutoff_exact"
    ] + [ROW_MODULE + f".segment{i:03d}" for i in range(count)] + [
        ROW_MODULE + "." + name for name in (
            "residual_closed", "position", "accepted", "closed")
    ] + [
        "E1052Session9464.Row678.SegmentedReview." + name for name in (
            "position_exact", "accepted_exact", "closed_exact")
    ]


def source_record(repository, head, path, module, expected_sha=None, origin=None):
    raw, pin = committed(repository, head, path)
    if expected_sha is not None:
        require(pin["sha256"] == expected_sha, "Frozen source changed: " + path)
    pin["module"] = module
    pin["stage_path"] = module.replace(".", "/") + ".lean"
    pin["imports"] = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",
                                raw.decode("utf-8"), re.M)
    if origin is not None:
        pin["origin_commit"] = origin
    return raw, pin


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--source-head", required=True)
    parser.add_argument("--gate-head", required=True)
    parser.add_argument("--generation-manifest", required=True)
    parser.add_argument("--witness", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    require(not args.out.exists(), "Use a fresh output directory")
    for path in (args.generation_manifest, args.witness):
        safe_path(path)
        require(path.startswith("verification/erdos1052/session-9464/row678/segmented/"),
                "Only owned generation evidence may be bound")
    gm_raw, gm_pin = committed(args.repository, args.source_head, args.generation_manifest)
    witness_raw, witness_pin = committed(args.repository, args.source_head, args.witness)
    gm = json.loads(gm_raw)
    claim_raw, claim_pin = committed(args.repository, args.source_head, CLAIM_PATH)
    claim = json.loads(claim_raw)
    require(claim_pin["sha256"] == CLAIM_SHA and claim["session"] == SESSION and
            claim["scope"] == SCOPE and claim["packet_index"] == 678, "Exact owned claim")
    claim_pin["commit"] = CLAIM_COMMIT
    require(gm["schema_version"] == 1 and gm["session_id"] == SESSION and
            gm["row"] == 678 and gm["w"] == 3593 and gm["e"] == 53 and
            gm["mode"] == "sixHoles" and gm["original_index"] == 8 and
            gm["certificate"] == claim["row"]["certificate"] and
            gm["chunk_fuel"] == 32 and gm["max_segments"] == 256 and
            gm["verified"] is False, "Exact unverified row generation")
    count = gm["segments"]
    require(type(count) is int and 1 <= count <= 256, "Fixed segment bound")
    require(gm["input_bytes"] == len(witness_raw) and
            gm["input_sha256"] == witness_pin["sha256"], "Witness binding")
    expected_rows = [ROW_MODULE + ".Cursors"] + [
        ROW_MODULE + f".Segment{i:03d}" for i in range(count)
    ] + [ROW_MODULE + ".Final"]
    require([item["module"] for item in gm["sources"]] == expected_rows,
            "Complete ordered generated module closure")
    axioms = original_contract_axioms(count)
    require(len(axioms) == count + 23 and gm["axiom_targets"] == axioms[14:-3],
            "Complete named row/dependency/contract audits")
    sources = []
    for module, path, sha, origin in DEPENDENCIES:
        _, pin = source_record(args.repository, args.source_head, path, module, sha, origin)
        sources.append(pin)
    for emitted in gm["sources"]:
        require(emitted["path"] == emitted["module"].replace(".", "/") + ".lean",
                "Generated module path")
        path = "lemmas/" + emitted["path"]
        _, pin = source_record(args.repository, args.source_head, path, emitted["module"])
        require(all(pin[key] == emitted[key] for key in ("bytes", "sha256", "git_blob")),
                "Committed generated bytes differ from authenticated output")
        sources.append(pin)
    _, reference = committed(args.repository, args.source_head, claim["source_path"])
    require(reference["sha256"] == claim["source_sha256"] and
            reference["git_blob"] == claim["source_git_blob"], "Original row reference")
    reference["origin_commit"] = claim["source_commit"]
    reference["purpose"] = "Uncompiled immutable original statement reference"
    require(gm["original_source_commit"] == reference["origin_commit"] and
            gm["original_source_path"] == reference["repo_path"] and
            gm["original_source_git_blob"] == reference["git_blob"] and
            gm["original_source_sha256"] == reference["sha256"], "Original generation source")
    template_raw, template_pin = committed(args.repository, args.source_head, TEMPLATE_PATH)
    require(template_pin["sha256"] == TEMPLATE_SHA, "Independent literal template changed")
    contract = template_raw.rstrip() + b"\n\n" + (
        "\n".join("#print axioms " + name for name in axioms) + "\n").encode()
    contract_pin = {
        "module": ROW_MODULE + ".Contract",
        "repo_path": PREFIX + "/Contract.lean",
        "stage_path": (ROW_MODULE + ".Contract").replace(".", "/") + ".lean",
        "imports": [ROW_MODULE + ".Final"],
        **binding(contract),
    }
    driver, driver_pin = committed(args.repository, args.gate_head, PREFIX + "/verify.py")
    workflow, workflow_pin = committed(
        args.repository, args.gate_head, PREFIX + "/prepared-workflow.yml")
    manifest = {
        "schema_version": 1,
        "session_id": SESSION,
        "scope": SCOPE,
        "additional_claimed_scopes": [],
        "status": "COMMITTED_SOURCE_CANDIDATE_UNVERIFIED",
        "packet_index": 678,
        "row": claim["row"],
        "claim": claim_pin,
        "reference_sources": [reference],
        "proved_dependency_source_commit": DEPENDENCY_SOURCE_COMMIT,
        "source_head": args.source_head,
        "segment_count": count,
        "generation_manifest": gm_pin,
        "witness": witness_pin,
        "contract_template": template_pin,
        "sources": sources,
        "contract": contract_pin,
        "axiom_targets": axioms,
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "resource_policy": POLICY,
        "upstream_reference": UPSTREAM_REFERENCE,
        "requested_packet_indices": [678],
        "initial_acceptance_claim": False,
        "whole_H3_proved": False,
        "stock_verdict": None,
    }
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    launch = {
        "schema_version": 1,
        "session_id": SESSION,
        "scope": SCOPE,
        "packet_index": 678,
        "enabled": False,
        "historical_head": HISTORICAL,
        "claim_sha256": CLAIM_SHA,
        "script_sha256": driver_pin["sha256"],
        "manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "contract_sha256": contract_pin["sha256"],
        "workflow_sha256": workflow_pin["sha256"],
    }
    args.out.mkdir(parents=True)
    (args.out / "verify.py").write_bytes(driver)
    (args.out / "prepared-workflow.yml").write_bytes(workflow)
    (args.out / "Contract.lean").write_bytes(contract)
    (args.out / "manifest.json").write_bytes(manifest_bytes)
    (args.out / "launch.json").write_text(json.dumps(launch, indent=2) + "\n")
    summary = {
        "source_head": args.source_head,
        "gate_head": args.gate_head,
        "segment_count": count,
        "proof_modules": len(sources) + 1,
        "named_axiom_reports": len(axioms),
        "proof_execution_performed": False,
        "launch_enabled": False,
        "files": {path.name: binding(path.read_bytes()) for path in sorted(args.out.iterdir())},
    }
    (args.out / "preparation.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
