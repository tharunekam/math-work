#!/usr/bin/env python3
"""Freeze row726 source inputs and an INERT launch; never run Lean or modify proof files."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re

EXPECTED_PACKET_SHA256 = "0f9970d1f4d4a0fab8f1e38cd3b0ff78fff137a9d8501e30cb9231dfe47874a6"
SOURCE_SESSION = "sess-20261214-0600-9a73"
SOURCE_CLAIM = "1c7d5320e58b28e03e4db80deb68a2ffb5b50080"
SOURCE_SCOPE = "h3_row726_ordinary16693_compact_9a73"
SOURCE_CHECKPOINT = "9ca23ca3d1727737c81a06f39f27e8fea1d185b9"
PACKET_PATH = "verification/erdos1052/session-9a73/row726/source-packet.json"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--proof-packet", type=Path, required=True)
    ap.add_argument("--source-root", type=Path, required=True)
    ap.add_argument("--source-checkpoint", required=True)
    args = ap.parse_args()
    gate = Path(__file__).resolve().parent
    proof, source_root = args.proof_packet.resolve(), args.source_root.resolve()
    spec = importlib.util.spec_from_file_location("row726_source_gate", gate / "verify.py")
    v = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    v.require(re.fullmatch(r"[0-9a-f]{40}", args.source_checkpoint) and args.source_checkpoint == SOURCE_CHECKPOINT,
              "invalid or substituted immutable source checkpoint")
    raw_packet = (proof / PACKET_PATH).read_bytes()
    v.require(hashlib.sha256(raw_packet).hexdigest() == EXPECTED_PACKET_SHA256,
              "frozen source-packet bytes changed")
    packet = json.loads(raw_packet)
    v.require(packet["schema_version"] == "e1052.row726.source-packet.v1"
              and packet["session_id"] == SOURCE_SESSION and packet["scope"] == SOURCE_SCOPE
              and packet["claim_commit"] == SOURCE_CLAIM and SOURCE_SCOPE == v.SCOPE, "source-packet identity changed")
    v.require(packet["original_header"]["source_commit"] == v.ORIGINAL_SOURCE_COMMIT,
              "original header commit changed")
    source_bytes = {}

    def read_item(item):
        rel = v.relative(item["repo_path"])
        for base in (proof, source_root):
            path = base / rel
            if path.is_file():
                v.require(not path.is_symlink() and path.resolve().is_relative_to(base),
                          "source path escapes the selected source root")
                raw = path.read_bytes()
                v.require(v.binding(raw) == {k:item[k] for k in ("bytes", "sha256", "git_blob")},
                          "candidate source changed: " + item["repo_path"])
                source_bytes[item["repo_path"]] = raw
                return raw
        raise RuntimeError("missing candidate source: " + item["repo_path"])

    def clean(item, original=False):
        keys = ["repo_path", "bytes", "sha256", "git_blob"]
        if original:
            keys += ["index", "body_sha256", "start_action", "end_action", "fuel"]
        else:
            keys += ["module", "stage_path", "imports"]
            keys += [k for k in ("segments", "axiom_targets") if k in item]
        result = {k:item[k] for k in keys}
        read_item(result)
        return result

    foundation = [clean(x) for x in packet["foundation"]] + [clean(packet["checkpoints"])]
    originals = [clean(x, original=True) for x in packet["original_segments"]]
    groups = [clean(x) for x in packet["selected_batches"]]
    final, literal, named = [clean(packet[k]) for k in ("final", "literal_audit", "named_audit")]
    read_item(v.ORIGINAL_HEADER)
    packet_input = {"repo_path": PACKET_PATH, **v.binding(raw_packet)}
    source_bytes[PACKET_PATH] = raw_packet
    final_text = source_bytes[final["repo_path"]].decode()
    selected = foundation + groups + [final, literal, named]
    total = sum(x["bytes"] for x in selected)
    v.require(total == packet["selected_source_bytes"], "source-packet closure total changed")
    manifest = {
        "schema_version": 1, "session_id": v.SESSION, "scope": v.SCOPE,
        "claim_commit": v.CLAIM, "source_checkpoint": args.source_checkpoint,
        "source_provenance": {"session_id": SOURCE_SESSION, "claim_commit": SOURCE_CLAIM,
                              "scope": SOURCE_SCOPE, "checkpoint": SOURCE_CHECKPOINT},
        "resource_policy": v.POLICY, "allowed_axioms": sorted(v.ALLOWED),
        "original_source_commit": v.ORIGINAL_SOURCE_COMMIT,
        "original_header": v.ORIGINAL_HEADER,
        "target": {k:packet["target"][k] for k in v.TARGET},
        "foundation": foundation,
        "inputs": [v.ORIGINAL_HEADER, packet_input],
        "original_segments": originals,
        "final_nonimport_sha256": hashlib.sha256(final_text[final_text.index("\n/-!"):].encode()).hexdigest(),
        "toolchain": {"name":v.TOOLCHAIN, "commit":v.LEAN_COMMIT,
                      "archive_sha256":v.ARCHIVE_SHA, "binary_sha256":v.BINARIES,
                      "mathlib_loaded":False},
        "stage": {"frozen":True, "segment_modules":groups, "final":final,
                  "literal_audit":literal, "named_audit":named,
                  "selected_source_bytes":total, "status":"FROZEN_SOURCE_CANDIDATE_NOT_EXECUTED"},
        "generator_evidence_status":"Untrusted candidate trace; only hosted strict source and separate native replay establish proof.",
        "original_row_726_proved":False, "whole_H3_proved":False, "stock_verdict":None,
    }
    _, checked_sources, facts, _ = v.validate_source_bytes(manifest, source_bytes)
    v.require([x["module"] for x in checked_sources] == packet["selected_module_order"],
              "source module ordering changed")
    v.save(gate / "manifest.json", manifest)
    pins = {name:v.file_info(gate/name)["sha256"] for name in
            ("verify.py", "export.py", "install-lean.sh", "prepared-workflow.yml", "manifest.json")}
    launch = {"schema_version":1, "session_id":v.SESSION, "scope":v.SCOPE,
              "enabled":False, "mode":"full", "pins":pins,
              "reason":"INERT frozen one-stage full candidate. Root must review and enable the launch; no row726 source/native gate has run."}
    v.save(gate / "launch.json", launch)
    summary = {"status":"STATIC_SOURCE_PREFLIGHT_PASSED", "proof_executed":False,
               "session_id":v.SESSION, "scope":v.SCOPE,
               "source_checkpoint":args.source_checkpoint,
               "source_packet":v.binding(raw_packet),
               "selected_modules":len(selected), "selected_source_bytes":total,
               "segment_count":v.SEGMENT_COUNT, "original_actions":v.TOTAL_ACTIONS,
               "axiom_target_count":len(named["axiom_targets"]),
               "expected_recorded_commands":2+2*len(selected),
               "manifest":v.file_info(gate/"manifest.json"), "launch":v.file_info(gate/"launch.json"),
               "source_audits":facts}
    v.save(gate / "static-preflight.json", summary)
    print(json.dumps({k:summary[k] for k in ("status","proof_executed","selected_modules",
        "selected_source_bytes","segment_count","original_actions","axiom_target_count",
        "expected_recorded_commands","manifest","launch")},indent=2))


if __name__ == "__main__":
    main()
