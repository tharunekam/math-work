#!/usr/bin/env python3
"""Freeze exact row700 inputs after their source checkpoint, before Lean gates.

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
PREFIX = "verification/erdos1052/session-026b/row700/"
VERIFY_SHA256 = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
FIXED = {'PureNumericDefault.lean': {'bytes': 350975, 'sha256': 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'git_blob': '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'}, 'lemmas/H3ResidualF2f3/Composition.lean': {'bytes': 10183, 'sha256': 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', 'git_blob': '99f5e92b51879b5abea45d88790fe29eb2442891'}, 'lemmas/H3SegmentedF2f3/Adapter.lean': {'bytes': 3935, 'sha256': '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'git_blob': 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'}, 'ExpectedTypes700.lean': {'bytes': 1852, 'sha256': '7409a357b52e55832a9e19ee83eb266c1e231b995b338e49c4097c15fa737980', 'git_blob': 'e15ea245d1c809dcfece2ba533b39155b2c92c5e'}, 'original/CellOrdinary22133.lean': {'bytes': 1144, 'sha256': 'd20a73bf4d1a359475731052ff1fadf23c2f1852e6372569cb758b73846de560', 'git_blob': '598a6642a34c8356675c0f2e43eb935e3435ee38'}}
MODULES = ['PureNumericDefault', 'lemmas.H3ResidualF2f3.Composition', 'lemmas.H3SegmentedF2f3.Adapter', 'lemmas.E1052Session026b.Row700.Cursors', 'lemmas.E1052Session026b.Row700.Segment00', 'lemmas.E1052Session026b.Row700.Segment01', 'lemmas.E1052Session026b.Row700.Segment02', 'lemmas.E1052Session026b.Row700.Segment03', 'lemmas.E1052Session026b.Row700.Segment04', 'lemmas.E1052Session026b.Row700.Segment05', 'lemmas.E1052Session026b.Row700.Segment06', 'lemmas.E1052Session026b.Row700.Segment07', 'lemmas.E1052Session026b.Row700.Segment08', 'lemmas.E1052Session026b.Row700.Segment09', 'lemmas.E1052Session026b.Row700.Segment10', 'lemmas.E1052Session026b.Row700.Segment11', 'lemmas.E1052Session026b.Row700.Segment12', 'lemmas.E1052Session026b.Row700.Segment13', 'lemmas.E1052Session026b.Row700.Segment14', 'lemmas.E1052Session026b.Row700.Segment15', 'lemmas.E1052Session026b.Row700.Segment16', 'lemmas.E1052Session026b.Row700.Segment17', 'lemmas.E1052Session026b.Row700.Segment18', 'lemmas.E1052Session026b.Row700.Segment19', 'lemmas.E1052Session026b.Row700.Segment20', 'lemmas.E1052Session026b.Row700.Segment21', 'lemmas.E1052Session026b.Row700.Segment22', 'lemmas.E1052Session026b.Row700.Segment23', 'lemmas.E1052Session026b.Row700.Segment24', 'lemmas.E1052Session026b.Row700.Segment25', 'lemmas.E1052Session026b.Row700.Final', 'ExpectedTypes700']
AXIOM_TARGETS = ['H3ResidualF2f3.residual_singleton', 'H3ResidualF2f3.child_splice', 'H3ResidualF2f3.decode_succ', 'H3ResidualF2f3.advance_preserves_residual', 'H3ResidualF2f3.compose_segments', 'H3ResidualF2f3.decode_of_advance', 'H3ResidualF2f3.decode_of_segment_and_residual', 'H3ResidualF2f3.run_of_residual', 'H3ResidualF2f3.run_of_advance', 'H3ResidualF2f3.test_of_residual', 'H3ResidualF2f3.test_of_advance', 'H3SegmentedF2f3.cachedAdvance_eq', 'H3SegmentedF2f3.checkSegment_sound', 'H3SegmentedF2f3.checkSegment_preserves_residual', 'E1052Session026b.Row700.initial', 'E1052Session026b.Row700.cutoff_exact', 'E1052Session026b.Row700.segment00', 'E1052Session026b.Row700.segment01', 'E1052Session026b.Row700.segment02', 'E1052Session026b.Row700.segment03', 'E1052Session026b.Row700.segment04', 'E1052Session026b.Row700.segment05', 'E1052Session026b.Row700.segment06', 'E1052Session026b.Row700.segment07', 'E1052Session026b.Row700.segment08', 'E1052Session026b.Row700.segment09', 'E1052Session026b.Row700.segment10', 'E1052Session026b.Row700.segment11', 'E1052Session026b.Row700.segment12', 'E1052Session026b.Row700.segment13', 'E1052Session026b.Row700.segment14', 'E1052Session026b.Row700.segment15', 'E1052Session026b.Row700.segment16', 'E1052Session026b.Row700.segment17', 'E1052Session026b.Row700.segment18', 'E1052Session026b.Row700.segment19', 'E1052Session026b.Row700.segment20', 'E1052Session026b.Row700.segment21', 'E1052Session026b.Row700.segment22', 'E1052Session026b.Row700.segment23', 'E1052Session026b.Row700.segment24', 'E1052Session026b.Row700.segment25', 'E1052Session026b.Row700.residual_closed', 'E1052Session026b.Row700.position', 'E1052Session026b.Row700.accepted', 'E1052Session026b.Row700.closed', 'ExpectedTypes700.position_exact', 'ExpectedTypes700.accepted_exact', 'ExpectedTypes700.closed_exact']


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
        "ExpectedTypes700.lean": PREFIX + "review/ExpectedTypes700.lean",
        "original/CellOrdinary22133.lean": PREFIX + "inputs/CellOrdinary22133.lean",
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
    spec = importlib.util.spec_from_file_location("row700_canonical_verifier", verifier_file)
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
    all_paths.append("original/CellOrdinary22133.lean")
    owned_prefix = "lemmas/E1052Session026b/Row700/"
    expected_owned = {path for path in all_paths if path.startswith(owned_prefix)}
    actual_owned = {
        str(path.relative_to(root))
        for path in (root / owned_prefix).glob("*.lean")
    }
    need(actual_owned == expected_owned,
         "candidate row700 module inventory differs from Cursors, Segment00..25, Final")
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
        if path != "original/CellOrdinary22133.lean":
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
            "Original E1052 H3 packet row 700 only: ordinary mode, table index 741, "
            "base 22133, exponent 53, unchanged literal position/accepted/closed "
            "theorem triple. No whole-H3, stock-checker, publication, or merge verdict."
        ),
        "contract_module": "ExpectedTypes700",
        "sources": entries[:-1],
        "inputs": entries[-1:],
        "axiom_targets": AXIOM_TARGETS,
        "expected_counts": {
            "source_modules": 32, "candidate_modules": 28,
            "segments": 26, "segment_fuel": 32, "encoded_actions": 809,
            "cursors": 27, "literal_contracts": 3,
            "named_axiom_reports": 49, "canonical_commands": 67,
        },
        "independent_original_packet_review": {
            "ordinary_row_count": 849,
            "table_index": 741, "base": 22133, "exponent": 53,
            "mode": "ordinary", "cutoff_exponent": 54,
            "cutoff": 18014398509481984,
            "encoded_action_counts": {"0": 68, "1": 223, "8": 518},
            "original_source_blob": "598a6642a34c8356675c0f2e43eb935e3435ee38",
            "independent_contract_blob": "e15ea245d1c809dcfece2ba533b39155b2c92c5e",
        },
    }
    need(len(manifest["sources"]) == 32 and len(AXIOM_TARGETS) == 49,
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
        "modules": 32, "axiom_reports": 49, "canonical_commands": 67,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
