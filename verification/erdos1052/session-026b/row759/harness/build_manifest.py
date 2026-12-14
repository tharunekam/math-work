#!/usr/bin/env python3
"""Freeze exact row759 inputs after their source checkpoint, before Lean gates.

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
CLAIM = '5a5a94d0e9a245b8a05fa69ace49060832fb2821'
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
BASELINE_COMMIT = "15c2c23fd3b58a16336318e5bed431d5fd5975e6"
PREFIX = "verification/erdos1052/session-026b/row759/"
GENERATOR_CONTROL_SHA = 'c73898088155bde7fa8ce97ef25e1689ff04ba8fccc1e2603303ff78d8478b17'
VERIFY_SHA256 = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
FIXED = {'PureNumericDefault.lean': {'bytes': 350975, 'sha256': 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'git_blob': '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'}, 'lemmas/H3ResidualF2f3/Composition.lean': {'bytes': 10183, 'sha256': 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', 'git_blob': '99f5e92b51879b5abea45d88790fe29eb2442891'}, 'lemmas/H3SegmentedF2f3/Adapter.lean': {'bytes': 3935, 'sha256': '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'git_blob': 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'}, 'ExpectedTypes759.lean': {'bytes': 2067, 'sha256': '3a02b155d3a4a267a864871ddff8d3e31719693106e015d6bb3b0f945cf5a424', 'git_blob': '64f3cc1842f9b7ae66e5038f7e9b777afa429976'}, 'original/CellOrdinary8521.lean': {'bytes': 1359, 'sha256': '0e9562e656f7af0d2fd198bcec68c9d7b64e85f9d7535cd7d67db22298da3545', 'git_blob': '8a17eba428faaa65d9989ca22674f75f9582c64e'}}
MODULES = ['PureNumericDefault', 'lemmas.H3ResidualF2f3.Composition', 'lemmas.H3SegmentedF2f3.Adapter']
AXIOM_TARGETS = ['H3ResidualF2f3.residual_singleton', 'H3ResidualF2f3.child_splice', 'H3ResidualF2f3.decode_succ', 'H3ResidualF2f3.advance_preserves_residual', 'H3ResidualF2f3.compose_segments', 'H3ResidualF2f3.decode_of_advance', 'H3ResidualF2f3.decode_of_segment_and_residual', 'H3ResidualF2f3.run_of_residual', 'H3ResidualF2f3.run_of_advance', 'H3ResidualF2f3.test_of_residual', 'H3ResidualF2f3.test_of_advance', 'H3SegmentedF2f3.cachedAdvance_eq', 'H3SegmentedF2f3.checkSegment_sound', 'H3SegmentedF2f3.checkSegment_preserves_residual']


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
        "ExpectedTypes759.lean": PREFIX + "review/ExpectedTypes759.lean",
        "original/CellOrdinary8521.lean": PREFIX + "inputs/CellOrdinary8521.lean",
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
    spec = importlib.util.spec_from_file_location("row759_canonical_verifier", verifier_file)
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

    generator_file = Path(__file__).resolve().with_name("generate.py")
    need(binding(generator_file.read_bytes())["sha256"] == GENERATOR_CONTROL_SHA,
         "reviewed full-cursor control differs")
    generator_spec = importlib.util.spec_from_file_location("row759_cursor_control", generator_file)
    need(generator_spec is not None and generator_spec.loader is not None, "cannot load cursor validator")
    generator_control = importlib.util.module_from_spec(generator_spec)
    generator_spec.loader.exec_module(generator_control)
    cursor_path = root.parent / "generation/row759-cursors.json"
    cursor_raw = cursor_path.read_bytes()
    need(git_bytes(args.source_commit + ":" + PREFIX + "generation/row759-cursors.json") == cursor_raw,
         "full cursor trace differs from immutable candidate checkpoint")
    data = generator_control.cursor_data(cursor_raw)
    segments = data["segments"]
    modules = MODULES + ["lemmas.E1052Session026b.Row759.Cursors"] + [
        "lemmas.E1052Session026b.Row759.Segment%02d" % i for i in range(segments)] + [
        "lemmas.E1052Session026b.Row759.Final", "ExpectedTypes759"]
    targets = AXIOM_TARGETS + ["E1052Session026b.Row759.initial", "E1052Session026b.Row759.cutoff_exact"] + [
        "E1052Session026b.Row759.segment%02d" % i for i in range(segments)] + [
        "E1052Session026b.Row759." + name for name in ("residual_closed", "position", "accepted", "closed")] + [
        "ExpectedTypes759." + name for name in ("position_exact", "accepted_exact", "closed_exact")]
    emitted_path = root.parent / "generation/row759-generated-manifest.json"
    emitted_raw = emitted_path.read_bytes()
    need(git_bytes(args.source_commit + ":" + PREFIX + "generation/row759-generated-manifest.json") == emitted_raw,
         "generated source inventory differs from immutable candidate checkpoint")
    emitted = generator_control.unique_json(emitted_raw)
    need(emitted["session_id"] == SESSION and emitted["original_manifest_index"] == 759 and
         emitted["original_position"] == 197 and emitted["original_source_sha256"] ==
         FIXED["original/CellOrdinary8521.lean"]["sha256"] and emitted["exact_actions"] == 1070 and
         emitted["action_counts"] == {"0": 78, "1": 392, "8": 600} and
         emitted["segment_fuel"] == 32 and emitted["segments"] == segments and
         emitted["pending_counts"] == [len(c[0]) for c in data["cursors"]],
         "generated source inventory metadata differs from exact trace")
    expected_generated = ["source/" + m.replace(".", "/") + ".lean" for m in modules[3:-1]]
    need([row["path"] for row in emitted["files"]] == expected_generated,
         "generated source inventory is not the exact contiguous observed chain")
    for row in emitted["files"]:
        need(binding((root.parent / row["path"]).read_bytes())["sha256"] == row["sha256"],
             "generated source hash differs from the committed trace inventory")
    entries = []
    all_paths = [module.replace(".", "/") + ".lean" for module in modules]
    all_paths.append("original/CellOrdinary8521.lean")
    owned_prefix = "lemmas/E1052Session026b/Row759/"
    expected_owned = {path for path in all_paths if path.startswith(owned_prefix)}
    actual_owned = {
        str(path.relative_to(root))
        for path in (root / owned_prefix).glob("*.lean")
    }
    need(actual_owned == expected_owned,
         "candidate row759 module inventory differs from Cursors, the exact observed contiguous segments, Final")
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
        if path != "original/CellOrdinary8521.lean":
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
            "Original E1052 H3 packet row 759 only: ordinary mode, table index 197, "
            "base 8521, exponent 53, unchanged literal position/accepted/closed "
            "theorem triple. No whole-H3, stock-checker, publication, or merge verdict."
        ),
        "contract_module": "ExpectedTypes759",
        "sources": entries[:-1],
        "inputs": entries[-1:],
        "axiom_targets": targets,
        "expected_counts": {
            "source_modules": segments + 6, "candidate_modules": segments + 2,
            "segments": segments, "segment_fuel": 32, "encoded_actions": 1070,
            "cursors": segments + 1, "literal_contracts": 3,
            "named_axiom_reports": segments + 23, "canonical_commands": 2 * segments + 15,
        },
        "independent_original_packet_review": {
            "ordinary_row_count": 849,
            "table_index": 197, "base": 8521, "exponent": 53,
            "mode": "ordinary", "cutoff_exponent": 53,
            "cutoff": 9007199254740992,
            "encoded_action_counts": {"0": 78, "1": 392, "8": 600},
            "original_source_blob": "8a17eba428faaa65d9989ca22674f75f9582c64e",
            "independent_contract_blob": "64f3cc1842f9b7ae66e5038f7e9b777afa429976",
        },
    }
    need(len(manifest["sources"]) == segments + 6 and len(targets) == segments + 23,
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
        "modules": segments + 6, "axiom_reports": segments + 23, "canonical_commands": 2 * segments + 15,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
