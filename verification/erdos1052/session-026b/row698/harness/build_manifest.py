#!/usr/bin/env python3
"""Freeze exact row698 inputs after their source checkpoint, before Lean gates.

This is a source-binding preflight, not a proof verdict. It uses the unchanged
7a76 verifier's manifest and source checks. Every staged Lean byte is compared
with its committed repository path at the caller-pinned candidate commit.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess

SESSION = "sess-20261214-0607-026b"
CLAIM = '2371f445a9a0c571596c75f0f8bcd59681b55cf8'
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
BASELINE_COMMIT = "15c2c23fd3b58a16336318e5bed431d5fd5975e6"
PREFIX = "verification/erdos1052/session-026b/row698/"
VERIFY_SHA256 = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
FIXED = {'PureNumericDefault.lean': {'bytes': 350975, 'sha256': 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'git_blob': '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'}, 'lemmas/H3ResidualF2f3/Composition.lean': {'bytes': 10183, 'sha256': 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', 'git_blob': '99f5e92b51879b5abea45d88790fe29eb2442891'}, 'lemmas/H3SegmentedF2f3/Adapter.lean': {'bytes': 3935, 'sha256': '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'git_blob': 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'}, 'ExpectedTypes698.lean': {'bytes': 1846, 'sha256': '951f5c1a3dd83cdb670745f833675c49dfbb6ff26673b38b8f3b1e4babd68ac5', 'git_blob': '6b807c1b80c0a16d79fa8822e4fff6093c56ef97'}, 'original/CellOrdinary14437.lean': {'bytes': 1138, 'sha256': '112a1f805e8e7c6ccb4e12ba14f2a20a2e5fca9950cbe885a2c8304066850ae0', 'git_blob': '44d7ba148dad903eaf5e30a631dcb189368f2715'}}
MODULES = ['PureNumericDefault', 'lemmas.H3ResidualF2f3.Composition', 'lemmas.H3SegmentedF2f3.Adapter', 'lemmas.E1052Session026b.Row698.Cursors', 'lemmas.E1052Session026b.Row698.Segment00', 'lemmas.E1052Session026b.Row698.Segment01', 'lemmas.E1052Session026b.Row698.Segment02', 'lemmas.E1052Session026b.Row698.Segment03', 'lemmas.E1052Session026b.Row698.Segment04', 'lemmas.E1052Session026b.Row698.Segment05', 'lemmas.E1052Session026b.Row698.Segment06', 'lemmas.E1052Session026b.Row698.Segment07', 'lemmas.E1052Session026b.Row698.Segment08', 'lemmas.E1052Session026b.Row698.Segment09', 'lemmas.E1052Session026b.Row698.Segment10', 'lemmas.E1052Session026b.Row698.Segment11', 'lemmas.E1052Session026b.Row698.Segment12', 'lemmas.E1052Session026b.Row698.Segment13', 'lemmas.E1052Session026b.Row698.Segment14', 'lemmas.E1052Session026b.Row698.Segment15', 'lemmas.E1052Session026b.Row698.Segment16', 'lemmas.E1052Session026b.Row698.Segment17', 'lemmas.E1052Session026b.Row698.Segment18', 'lemmas.E1052Session026b.Row698.Segment19', 'lemmas.E1052Session026b.Row698.Segment20', 'lemmas.E1052Session026b.Row698.Segment21', 'lemmas.E1052Session026b.Row698.Segment22', 'lemmas.E1052Session026b.Row698.Segment23', 'lemmas.E1052Session026b.Row698.Segment24', 'lemmas.E1052Session026b.Row698.Final', 'ExpectedTypes698']
AXIOM_TARGETS = ['H3ResidualF2f3.residual_singleton', 'H3ResidualF2f3.child_splice', 'H3ResidualF2f3.decode_succ', 'H3ResidualF2f3.advance_preserves_residual', 'H3ResidualF2f3.compose_segments', 'H3ResidualF2f3.decode_of_advance', 'H3ResidualF2f3.decode_of_segment_and_residual', 'H3ResidualF2f3.run_of_residual', 'H3ResidualF2f3.run_of_advance', 'H3ResidualF2f3.test_of_residual', 'H3ResidualF2f3.test_of_advance', 'H3SegmentedF2f3.cachedAdvance_eq', 'H3SegmentedF2f3.checkSegment_sound', 'H3SegmentedF2f3.checkSegment_preserves_residual', 'E1052Session026b.Row698.initial', 'E1052Session026b.Row698.cutoff_exact', 'E1052Session026b.Row698.segment00', 'E1052Session026b.Row698.segment01', 'E1052Session026b.Row698.segment02', 'E1052Session026b.Row698.segment03', 'E1052Session026b.Row698.segment04', 'E1052Session026b.Row698.segment05', 'E1052Session026b.Row698.segment06', 'E1052Session026b.Row698.segment07', 'E1052Session026b.Row698.segment08', 'E1052Session026b.Row698.segment09', 'E1052Session026b.Row698.segment10', 'E1052Session026b.Row698.segment11', 'E1052Session026b.Row698.segment12', 'E1052Session026b.Row698.segment13', 'E1052Session026b.Row698.segment14', 'E1052Session026b.Row698.segment15', 'E1052Session026b.Row698.segment16', 'E1052Session026b.Row698.segment17', 'E1052Session026b.Row698.segment18', 'E1052Session026b.Row698.segment19', 'E1052Session026b.Row698.segment20', 'E1052Session026b.Row698.segment21', 'E1052Session026b.Row698.segment22', 'E1052Session026b.Row698.segment23', 'E1052Session026b.Row698.segment24', 'E1052Session026b.Row698.residual_closed', 'E1052Session026b.Row698.position', 'E1052Session026b.Row698.accepted', 'E1052Session026b.Row698.closed', 'ExpectedTypes698.position_exact', 'ExpectedTypes698.accepted_exact', 'ExpectedTypes698.closed_exact']


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest(),
    }


def repository_path(path):
    table = {
        "PureNumericDefault.lean": PREFIX + "inputs/PureNumericDefault.lean",
        "lemmas/H3ResidualF2f3/Composition.lean": PREFIX + "inputs/Composition.lean",
        "lemmas/H3SegmentedF2f3/Adapter.lean": PREFIX + "inputs/Adapter.lean",
        "ExpectedTypes698.lean": PREFIX + "review/ExpectedTypes698.lean",
        "original/CellOrdinary14437.lean": PREFIX + "inputs/CellOrdinary14437.lean",
    }
    return table.get(path, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    need(re.fullmatch(r"[0-9a-f]{40}", args.source_commit) is not None,
         "source commit must be a full immutable Git SHA")
    root = args.source_root.resolve(strict=True)
    repository = args.repository.resolve(strict=True)
    output = args.output.resolve()
    need(not output.exists(), "refusing to overwrite a frozen source manifest")

    verifier_file = Path(__file__).resolve().with_name("verify.py")
    need(binding(verifier_file.read_bytes())["sha256"] == VERIFY_SHA256,
         "canonical verifier differs from the preserved 7a76 bytes")
    spec = importlib.util.spec_from_file_location("row698_canonical_verifier", verifier_file)
    need(spec is not None and spec.loader is not None, "cannot load preserved verifier")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)

    def git_bytes(specification):
        completed = subprocess.run(
            ["git", "-C", str(repository), "show", specification],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
        need(completed.returncode == 0 and completed.stderr == b"",
             "cannot read exact committed source: " + specification)
        return completed.stdout

    check_commit = subprocess.run(
        ["git", "-C", str(repository), "rev-parse", "--verify",
         args.source_commit + "^{commit}"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    need(check_commit.returncode == 0 and check_commit.stderr == b"" and
         check_commit.stdout.decode().strip() == args.source_commit,
         "candidate source commit does not exist in the supplied repository")

    entries = []
    all_paths = [module.replace(".", "/") + ".lean" for module in MODULES]
    all_paths.append("original/CellOrdinary14437.lean")
    owned_prefix = "lemmas/E1052Session026b/Row698/"
    expected_owned = {path for path in all_paths if path.startswith(owned_prefix)}
    actual_owned = {
        str(path.relative_to(root))
        for path in (root / owned_prefix).glob("*.lean")
    }
    need(actual_owned == expected_owned,
         "candidate row698 module inventory differs from Cursors, Segment00..24, Final")
    for path in all_paths:
        local = verifier.source_path(root, path)
        data = local.read_bytes()
        actual = binding(data)
        if path in FIXED:
            need(actual == FIXED[path], "preserved input/contract bytes differ: " + path)
        remote_path = repository_path(path)
        need(git_bytes(args.source_commit + ":" + remote_path) == data,
             "staged source differs from checkpoint commit: " + path)
        entry = {
            "path": path, **actual,
            "repository": "tharunekam/math-work",
            "repository_path": remote_path,
            "source_commit": args.source_commit,
        }
        if path != "original/CellOrdinary14437.lean":
            entry["module"] = path[:-5].replace("/", ".")
        entries.append(entry)

    manifest = {
        "schema_version": 1,
        "session_id": SESSION,
        "claim_commit": CLAIM,
        "source_commit": args.source_commit,
        "source_commit_scope": (
            "Every listed module and original target input is byte-identical "
            "to its repository_path at source_commit. Preserved dependencies, "
            "original target, and independent contract also have independent fixed pins."
        ),
        "original_source_commit": ORIGINAL_COMMIT,
        "accepted_dependency_baseline_commit": BASELINE_COMMIT,
        "scope": (
            "Original E1052 H3 packet row 698 only: ordinary mode, table index 429, "
            "base 14437, exponent 53, unchanged literal position/accepted/closed "
            "theorem triple. No whole-H3, stock-checker, publication, or merge verdict."
        ),
        "contract_module": "ExpectedTypes698",
        "sources": entries[:-1],
        "inputs": entries[-1:],
        "axiom_targets": AXIOM_TARGETS,
        "expected_counts": {
            "source_modules": 31, "candidate_modules": 27,
            "segments": 25, "segment_fuel": 32, "encoded_actions": 782,
            "cursors": 26, "literal_contracts": 3,
            "named_axiom_reports": 48, "canonical_commands": 65,
        },
        "independent_original_packet_review": {
            "ordinary_row_count": 849,
            "table_index": 429, "base": 14437, "exponent": 53,
            "mode": "ordinary", "cutoff_exponent": 58,
            "cutoff": 288230376151711744,
            "encoded_action_counts": {"0": 62, "1": 242, "8": 478},
            "original_source_blob": "44d7ba148dad903eaf5e30a631dcb189368f2715",
            "independent_contract_blob": "6b807c1b80c0a16d79fa8822e4fff6093c56ef97",
        },
    }
    need(len(manifest["sources"]) == 31 and len(AXIOM_TARGETS) == 48,
         "unexpected frozen gate counts")
    verifier.validate_manifest(manifest)
    verifier.check_sources(root, manifest)
    payload = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        stream.write(payload)
    print(json.dumps({
        "status": "SOURCE_BOUND_ONLY_NATIVE_PROOF_GATES_PENDING",
        "source_commit": args.source_commit, "manifest": str(output),
        **binding(payload),
        "modules": 31, "axiom_reports": 48, "canonical_commands": 65,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
