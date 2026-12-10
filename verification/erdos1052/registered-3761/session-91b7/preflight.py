#!/usr/bin/env python3
"""Replay the one-byte 3761 documentation repair using only the standard library.

This checks the immutable original artifact and creates the clean source pair.
It does not compile Lean, change Git, or claim acceptance of the edited source.
"""
from __future__ import annotations

import difflib
import hashlib
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parent
ARTIFACT_SHA256 = "5ee9715e7761a75a17eb1869e9cb31776b22618a5e160ae501ecd76ddeafda36"
BASE = "0279d7b5dd3bbb3d2fe01f4ae202e7db91d91124"
FIRST = "956f0f461d4df8a463161db77d5fb02514c1725a"
HEAD = "b70497767a5cbfe490dce56862b512ce989eceb9"
STEM = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1"
PATHS = ["reductions/" + STEM + ".lean", "proofs/" + STEM + ".H1.lean"]
ORIGINAL_SHA256 = [
    "7a5abe43709f27b1b2207576086399f2a11eddefefb4411d4571fbe3d8195f7e",
    "1e6323f8f5080ef62718e39262877578e1db3c1b7c2fe2f13e3c91aafe1fdf01",
]
ORIGINAL_BLOBS = [
    "71835d077375974bd35f302d4e8a326c39a1df51",
    "c67116797aace5597e9906d25411923e2f2bee39",
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_hash(kind: bytes, data: bytes) -> str:
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_text(path: Path) -> str:
    return path.read_bytes().decode("utf-8")


def main() -> None:
    archive = ROOT / "original-artifact.zip"
    assert sha256(archive.read_bytes()) == ARTIFACT_SHA256
    member_hashes = {}
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for name in z.namelist():
            member = ROOT / "original" / name
            assert member.resolve().is_relative_to((ROOT / "original").resolve())
            data = z.read(name)
            assert member.read_bytes() == data, name
            member_hashes[name] = sha256(data)

    binding = json.loads(read_text(ROOT / "original-metadata.json"))
    assert [binding[k] for k in ["base", "first", "head"]] == [BASE, FIRST, HEAD]
    assert sha256((ROOT / "original/ordered.bundle").read_bytes()) == binding["bundle_sha256"]
    reports = []
    diff = ""
    for index, relative_path in enumerate(PATHS):
        stage = ROOT / "original" / f"file-{index + 1}"
        source = (stage / "source.lean").read_bytes()
        assert read_text(stage / "source-path.txt").strip() == relative_path
        assert sha256(source) == ORIGINAL_SHA256[index]
        assert git_hash(b"blob", source) == ORIGINAL_BLOBS[index]
        assert read_text(stage / "source.sha256").split()[0] == ORIGINAL_SHA256[index]
        assert read_text(stage / "source.git-blob").strip() == ORIGINAL_BLOBS[index]
        commit = [FIRST, HEAD][index]
        parent = [BASE, FIRST][index]
        assert read_text(stage / "commit.txt").strip() == commit
        assert read_text(stage / "parent.txt").strip() == parent
        commit_object = (stage / "commit-object.txt").read_bytes()
        assert git_hash(b"commit", commit_object) == commit
        assert b"parent " + parent.encode() + b"\n" in commit_object.split(b"\n\n", 1)[0] + b"\n"
        assert b"sess-20261209-0448-fc75c0" in commit_object
        assert read_text(stage / "exit-code.txt").strip() == "0"
        verdict = json.loads(read_text(stage / "verdict.json"))
        assert verdict["file"] == relative_path
        assert verdict["ok"] is True and verdict["errors"] == []
        assert verdict["verdict"] == "accepted"
        assert verdict["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
        assert "sorryAx" not in verdict.get("log", "")
        assert binding["files"][index]["path"] == relative_path
        assert binding["files"][index]["commit"] == commit
        assert binding["files"][index]["blob"] == ORIGINAL_BLOBS[index]
        assert binding["files"][index]["sha256"] == ORIGINAL_SHA256[index]
        assert verdict["target"] == binding["files"][index]["target"]
        assert verdict["theorem"] == binding["files"][index]["name"]
        if index == 0:
            assert source.count(b"/-!") == 1
            assert "warning:" not in verdict["log"]
            repaired = source
            change = None
        else:
            assert source.count(b"/-!") == 2
            first = source.index(b"/-!")
            offset = source.index(b"/-!", first + 3)
            line = source[:offset].count(b"\n") + 1
            assert line == 939
            assert source[offset:offset + 4] == b"/-!\n"
            assert source[offset:].startswith(b"/-!\nEvery divisor of the odd binary half-exponent")
            assert verdict["log"].count("warning:") == 1
            assert "939:0: warning: This file has more than one module docstring" in verdict["log"]
            repaired = source[:offset + 2] + source[offset + 3:]
            assert len(repaired) == len(source) - 1
            assert repaired.count(b"/-!") == 1
            assert repaired[:offset + 2] == source[:offset + 2]
            assert repaired[offset + 2:] == source[offset + 3:]
            # Both delimiters begin a Lean block comment. Only its module-doc
            # annotation is removed; every other source byte is unchanged.
            assert source.replace(b"/-!", b"/-") == repaired.replace(b"/-!", b"/-")
            diff = "".join(difflib.unified_diff(
                source.decode().splitlines(keepends=True),
                repaired.decode().splitlines(keepends=True),
                fromfile="a/" + relative_path, tofile="b/" + relative_path,
            ))
            change = {"line": line, "zero_based_byte_offset": offset + 2,
                      "removed_hex": "21", "old_line": "/-!", "new_line": "/-",
                      "all_other_bytes_identical": True,
                      "module_doc_normalized_sources_identical": True}
        output = ROOT / "clean" / relative_path
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(repaired)
        reports.append({
            "path": relative_path,
            "original_commit": commit,
            "original_parent": parent,
            "research_workflow_head": read_text(stage / "source-commit.txt").strip(),
            "original_sha256": sha256(source),
            "original_git_blob": git_hash(b"blob", source),
            "original_bytes": len(source),
            "clean_sha256": sha256(repaired),
            "clean_git_blob": git_hash(b"blob", repaired),
            "clean_bytes": len(repaired),
            "source_path": "clean/" + relative_path,
            "theorem": verdict["theorem"],
            "target": verdict["target"],
            "original_verdict": verdict["verdict"],
            "original_reason": verdict["reason"],
            "original_verdict_sha256": sha256((stage / "verdict.json").read_bytes()),
            "original_lint_sha256": sha256((stage / "lint.json").read_bytes()),
            "change": change,
        })
    (ROOT / "comment-only.patch").write_bytes(diff.encode())
    tree = read_text(ROOT / "original/checker-tree.txt")
    assert "811104a5e4640936c6756b6af84cebb84c13f9bc\ttools/check.sh" in tree
    original_tools = {
        m.group(2): m.group(1)
        for m in re.finditer(r"^\d+ blob ([0-9a-f]{40})\t(.*)$", tree, re.M)
    }
    report = {
        "schema": "3761-comment-repair-preflight-v1",
        "repair_session": "sess-20261210-0029-91b7",
        "verified_claim_commit": "d38ed98c32451e7542b6d07b091bd6aca41b568e",
        "original_author_session": "sess-20261209-0448-fc75c0",
        "artifact": {"id": 16293108659, "run_id": 48235563787,
                     "job_id": 148069657992, "sha256": ARTIFACT_SHA256,
                     "bytes": archive.stat().st_size,
                     "url": "https://github.com/tharunekam/math-work/actions/runs/48235563787/artifacts/16293108659"},
        "original_chain": [BASE, FIRST, HEAD],
        "ordered_bundle_sha256": binding["bundle_sha256"],
        "original_prerequisite_and_tool_blobs": binding["canonical_tool_and_parent_blobs"],
        "original_oma_guard_in_checker_tree": "tools/oma_guard.lean" in original_tools,
        "original_artifact_members_sha256": member_hashes,
        "files": reports,
        "diff_sha256": sha256(diff.encode()),
        "preflight_passed": True,
        "fresh_stock_verdict": "pending; root owns current-main packaging and checker run",
        "scope": "One module-doc bang removed; all declarations, imports, proof bytes, and attribution text preserved.",
    }
    (ROOT / "preflight.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
    print(json.dumps({"preflight_passed": True, "artifact_sha256": ARTIFACT_SHA256,
                      "files": [{k: row[k] for k in ["path", "clean_sha256", "clean_git_blob", "clean_bytes", "change"]}
                                for row in reports]}, indent=2))


if __name__ == "__main__":
    main()
