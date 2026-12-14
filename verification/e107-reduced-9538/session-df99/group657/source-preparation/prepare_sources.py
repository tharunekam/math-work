#!/usr/bin/env python3
"""Prepare the ten atomically owned Group657 sources without changing proofs.

Only the five original credit-block markers, four outer validation namespaces,
and the exact four-solution composition are introduced. No Git writes occur.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


SESSION = "sess-20261214-0410-df99"
CLAIM_COMMIT = "6f2b26ae6b8ac036ea79c675fb952be67cda6e81"
CLAIM_PATH = "verification/e107-reduced-9538/session-df99/group657/claim.json"
SOURCE_COMMIT = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
PREFIX = "lemmas/E107SessionDf99/PacketGroups/Group657/"
PROBLEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
ROOT_NAMESPACE = "OMA.R_" + PROBLEM.replace(".", "_") + "_R2"
QUADRANT_NAMESPACE = ROOT_NAMESPACE + "_H3_R2"
INTERMEDIATE_NAMESPACE = QUADRANT_NAMESPACE + "_H2_R1"
CREDIT_MARKER = b"/-\nCanonical certificate packaging by sess-20261211-2248-l8f5."
EXPECTED = {
    "reduction10": ("Intermediate.lean", "eccec92af90c3b3fdcd712cbf6f011bebc1f2ff47765bbe6e0e9d6ec5a38b501"),
    "leaf23": ("Leaf23.lean", "d4a429dad8c0d75cabc0ed66b7ffe2d462c2a6e83afdfa81a5152c7897a9cc39"),
    "leaf24": ("Leaf24.lean", "259ed32b4eec50ca1e804c20e9828ebcd3e132135b9a7f605ea355e9770c6aa7"),
    "leaf25": ("Leaf25.lean", "a8b46bec1baa60540b132d768722a1168c34d9de3d3b7c8cf6d56c3c443252f7"),
    "leaf26": ("Leaf26.lean", "aee58f859a305526cdb946046b19281b00db2cfc7837c28dc348f839b0eaae3b"),
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def strip_comments(source: str) -> str:
    """Strip nested block and line comments for a source-token inventory only."""
    result = []
    index = 0
    depth = 0
    while index < len(source):
        if depth:
            if source.startswith("/-", index):
                depth += 1
                index += 2
            elif source.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                if source[index] == "\n":
                    result.append("\n")
                index += 1
        elif source.startswith("/-", index):
            depth = 1
            result.append(" ")
            index += 2
        elif source.startswith("--", index):
            end = source.find("\n", index)
            index = len(source) if end == -1 else end
        else:
            result.append(source[index])
            index += 1
    assert depth == 0, "unbalanced source comments"
    return "".join(result)


def repair_header(original: bytes) -> tuple[bytes, int]:
    assert original.count(CREDIT_MARKER) == 1
    insertion = original.index(CREDIT_MARKER) + 2
    repaired = original[:insertion] + b"!" + original[insertion:]
    assert repaired[:insertion] + repaired[insertion + 1:] == original
    assert len(repaired) == len(original) + 1
    return repaired, insertion


def wrap_leaf(repaired: bytes, namespace: str) -> tuple[bytes, dict]:
    marker_start = repaired.index(b"/-!\nCanonical certificate packaging")
    insertion = repaired.index(b"-/\n", marker_start) + 3
    opening = ("namespace " + namespace + "\n\n").encode()
    ending = ("\nend " + namespace + "\n").encode()
    wrapped = repaired[:insertion] + opening + repaired[insertion:] + ending
    assert wrapped.count(opening) == 1 and wrapped.endswith(ending)
    inverse = wrapped[:-len(ending)]
    inverse = inverse[:insertion] + inverse[insertion + len(opening):]
    assert inverse == repaired
    return wrapped, {
        "namespace": namespace,
        "opening": opening.decode(),
        "ending": ending.decode(),
        "opening_byte_offset": insertion,
        "inserted_bytes": len(opening) + len(ending),
        "inverse_recovers_repaired_original_exactly": True,
    }


def close_source() -> bytes:
    source = """import E107Group657ValidationLeaf23_Df99
import E107Group657ValidationLeaf24_Df99
import E107Group657ValidationLeaf25_Df99
import E107Group657ValidationLeaf26_Df99

/-!
# Closure of the original Erdős 107 packet on [657,716)

Composition by sess-20261214-0410-df99. The original reducer and certificate
proofs are unchanged, apart from genuine module-header markers and separately
scoped validation namespaces. The source credit of sess-20261211-2248-l8f5,
n2xr, 7759, 3823, W9061580/W9061629, b95b, 92ea, a639 and all original
registered-parent, geometric, selection, classification, solver, resolution
and certificate authors is preserved. This theorem closes the original
Group657 premise; other quadrant and registered-root premises remain explicit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace E107Group657Df99

/-- All original cases from 657 through 715 are refuted. -/
theorem closed : @TARGET@ :=
  @REDUCER@.main
    E107Group657Leaf23_Df99.OMA.solution
    E107Group657Leaf24_Df99.OMA.solution
    E107Group657Leaf25_Df99.OMA.solution
    E107Group657Leaf26_Df99.OMA.solution

end E107Group657Df99
"""
    return source.replace("@TARGET@", QUADRANT_NAMESPACE + ".H2").replace("@REDUCER@", INTERMEDIATE_NAMESPACE).encode()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    repo = args.repo.resolve()

    def read_at(commit: str, path: str) -> bytes:
        return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])

    claim_bytes = read_at(CLAIM_COMMIT, CLAIM_PATH)
    claim = json.loads(claim_bytes)
    assert claim["session_id"] == SESSION
    assert claim["scope"] == "e107_group657_exact_closure_df99"
    assert claim["owned_scope"]["source_prefix"] == PREFIX
    assert claim["owned_scope"]["target"] == QUADRANT_NAMESPACE + ".H2"
    assert claim["owned_scope"]["range"] == [657, 716]
    assert claim["owned_scope"]["extra_premises"] == 0
    expected_paths = {PREFIX + path for path in claim["owned_scope"]["source_files"]}
    assert len(expected_paths) == 10
    inputs = {row["id"]: row for row in claim["source_rows"]}
    manifest_bytes = read_at(SOURCE_COMMIT, claim["original_manifest"]["path"])
    assert sha(manifest_bytes) == claim["original_manifest"]["sha256"]
    frozen_inputs = {row["id"]: row for row in json.loads(manifest_bytes)["files"]}
    assert all(row == frozen_inputs[row["id"]] for row in claim["source_rows"])
    assert [inputs["leaf" + str(n)]["range"] for n in (23, 24, 25, 26)] == [
        [657, 671], [671, 682], [682, 702], [702, 716]]
    outputs: dict[str, bytes] = {}
    records = []

    for source_id, (name, expected_sha) in EXPECTED.items():
        row = inputs[source_id]
        original = read_at(SOURCE_COMMIT, row["source_path"])
        assert sha(original) == expected_sha == row["sha256"]
        assert len(original) == row["bytes"] and git_blob(original) == row["git_blob"]
        repaired, offset = repair_header(original)
        path = PREFIX + name
        outputs[path] = repaired
        record = {
            "source_id": source_id,
            "role": "stock_reduction" if source_id == "reduction10" else "stock_leaf",
            "path": path,
            "official_submission_path": row["path"],
            "range": row["range"],
            "target": row["target"],
            "theorem": row["theorem"],
            "imports": row["imports"],
            "source_commit": SOURCE_COMMIT,
            "source_path": row["source_path"],
            "source_sha256": sha(original),
            "source_git_blob": git_blob(original),
            "source_bytes": len(original),
            "delta": {
                "kind": "one genuine module-docstring marker",
                "byte_offset": offset,
                "inserted_utf8": "!",
                "inverse_recovers_original_exactly": True,
            },
        }
        if source_id == "reduction10":
            record["staging_module"] = row["module"]
        else:
            number = int(source_id.removeprefix("leaf"))
            record["staging_module"] = f"E107Group657OriginalLeaf{number}_Df99"
        records.append(record)
        if source_id != "reduction10":
            namespace = f"E107Group657Leaf{number}_Df99"
            wrapped, delta = wrap_leaf(repaired, namespace)
            wrapper_path = PREFIX + "Validation/" + name
            outputs[wrapper_path] = wrapped
            records.append({
                "source_id": source_id,
                "role": "validation_leaf",
                "path": wrapper_path,
                "staging_module": f"E107Group657ValidationLeaf{number}_Df99",
                "range": row["range"],
                "namespace": namespace,
                "theorem": namespace + ".OMA.solution",
                "target": row["target"],
                "imports": row["imports"],
                "repaired_source_path": path,
                "repaired_source_sha256": sha(repaired),
                "source_commit": SOURCE_COMMIT,
                "source_path": row["source_path"],
                "source_sha256": sha(original),
                "delta": delta,
            })

    closure_path = PREFIX + "Validation/CloseGroup.lean"
    outputs[closure_path] = close_source()
    records.append({
        "role": "exact_group_composition",
        "path": closure_path,
        "staging_module": "E107Group657CloseDf99",
        "theorem": "E107Group657Df99.closed",
        "target": QUADRANT_NAMESPACE + ".H2",
        "range": [657, 716],
        "extra_premises": 0,
        "reducer": INTERMEDIATE_NAMESPACE + ".main",
        "premise_providers": [f"E107Group657Leaf{n}_Df99.OMA.solution" for n in (23, 24, 25, 26)],
        "imports": [f"E107Group657ValidationLeaf{n}_Df99" for n in (23, 24, 25, 26)],
        "strict_implicit_flags": ["autoImplicit=false", "relaxedAutoImplicit=false"],
    })
    assert set(outputs) == expected_paths
    for path, data in outputs.items():
        assert len(data) < 524288, path
        code = strip_comments(data.decode())
        forbidden = re.findall(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", code)
        assert not forbidden, (path, forbidden)
        assert not any(token in code for token in ("#eval", "run_tac", "run_meta")), path
        destination = repo / path
        if destination.exists():
            assert destination.read_bytes() == data, "refusing to overwrite different source: " + path

    # Write only the exact ten paths authorized by the immutable claim.
    for path, data in outputs.items():
        destination = repo / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        if not destination.exists():
            destination.write_bytes(data)
        assert destination.read_bytes() == data
    for record in records:
        data = outputs[record["path"]]
        record.update(bytes=len(data), sha256=sha(data), git_blob=git_blob(data))

    root = claim["read_only_prerequisites"]["root"]
    root_data = read_at(root["commit"], root["path"])
    assert sha(root_data) == root["sha256"]
    assert read_at(CLAIM_COMMIT, root["path"]) == root_data
    peer = claim["read_only_prerequisites"]["third_quadrant"]
    original_quadrant = read_at(SOURCE_COMMIT, peer["original"]["source_path"])
    assert sha(original_quadrant) == peer["original"]["sha256"]
    assert git_blob(original_quadrant) == peer["original"]["git_blob"]
    prerequisites = {
        "root": {**root, "bytes": len(root_data), "git_blob": git_blob(root_data),
                 "unchanged_at_claim_commit": True, "modified_by_preparation": False},
        "third_quadrant": {**peer, "original_authenticated": True,
                           "modified_by_preparation": False, "candidate_authored_by_preparation": False,
                           "gate_binding_performed": False},
    }

    manifest = {
        "schema": "e107-group657-exact-source-preparation-v1",
        "session_id": SESSION,
        "claim_commit": CLAIM_COMMIT,
        "claim_path": CLAIM_PATH,
        "claim_sha256": sha(claim_bytes),
        "claim_readback_authorization": "Parent confirmed pushed and immediate readback before this source task.",
        "source_commit": SOURCE_COMMIT,
        "scope": claim["scope"],
        "original_manifest_sha256": sha(manifest_bytes),
        "claim_status_as_written": claim["status"],
        "status": "SOURCE_PREPARED_EXACT_INVERSES_PASS_LEAN_NOT_EXECUTED",
        "files": records,
        "read_only_prerequisites": prerequisites,
        "source_file_count": len(outputs),
        "maximum_source_bytes": max(map(len, outputs.values())),
        "default_source_cap_bytes": 524288,
        "source_token_inventory": {"sorry": 0, "admit": 0, "custom_axiom_declarations": 0,
                                   "unsafe": 0, "native_decide": 0},
        "original_credit_blocks_preserved": True,
        "all_original_stock_proof_data_type_bytes_preserved_after_marker_inverse": True,
        "all_validation_bodies_preserved_after_namespace_inverse": True,
        "extra_closure_premises": 0,
        "peer_quadrant_candidate_binding_pending": True,
        "lean_compiled": False,
        "kernel_checked": False,
        "official_stock_accepted": False,
        "group657_proved": False,
        "registered_root_proved": False,
        "reproducer": {"file": "prepare_sources.py", "sha256": sha(Path(__file__).read_bytes())},
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": manifest["status"], "claim_sha256": manifest["claim_sha256"],
                      "files": [{k: record[k] for k in ("path", "bytes", "sha256", "staging_module")} for record in records]}, indent=2))


if __name__ == "__main__":
    main()
