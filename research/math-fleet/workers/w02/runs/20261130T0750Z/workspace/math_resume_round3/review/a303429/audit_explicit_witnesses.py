#!/usr/bin/env python3
"""Independently check the explicit integer witnesses in the accepted proof."""
import hashlib
import json
from pathlib import Path
import re


def digest(path):
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def main():
    root = Path(__file__).resolve().parent
    source = (root / "proof.lean").read_text()
    verdict = json.loads((root / "verdict.json").read_text())
    branches = [line.strip() for line in source.splitlines() if line.strip().startswith("·")]
    assert len(branches) == 201
    assert branches[:2] == ["· intro h; omega"] * 2
    witnesses = []
    for n, line in enumerate(branches[2:], 2):
        m = re.fullmatch(r"· intro _; exact ⟨(\d+), (\d+), (\d+), (\d+), by norm_num⟩", line)
        assert m is not None, (n, line)
        k, m_, x, y = map(int, m.groups())
        assert 3 ** k + 5 ** m_ + x * x + y * y == n
        witnesses.append([n, k, m_, x, y])
    identity = digest(root / "proof.lean")
    assert identity["sha256"] == "92b5611d5ee7aedfe4c543f1c8d1cc8621446801f0a656254c401c8e377b128c"
    assert identity["git_blob"] == "14cd632e725acc6416e50d5c5f5af726077cca7f"
    assert verdict["verdict"] == "accepted" and verdict["ok"] is True
    assert verdict["target"] == "OMA.R_oeis_a303429_R1.H1"
    assert verdict["log"] == "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    report = {
        "repository": "tharunekam/open-math-agents",
        "target": "oeis-a303429.R1.H1",
        "pr": 27,
        "accepted_head": "a6d06e84bfb1a1b0840a8e187dda66ca2342bf54",
        "merge_commit": "56874291a02b0ae0984d9e390993087dd65f5ea4",
        "proof_identity": identity,
        "reduction_identity": digest(root / "reduction.lean"),
        "source_at_accepted_head_and_merge_read_back_identical": True,
        "workflow_run": 46371970653,
        "workflow_job": 141690655788,
        "verdict_artifact": 15354318625,
        "verdict_archive_sha256": "cee53182d94fe9665009c1e1681ea3ef40e7248ec1168483746f21a174116bfc",
        "source_branches": 201,
        "vacuous_cases": [0, 1],
        "substantive_witnesses_independently_checked": len(witnesses),
        "every_integer_from_2_through_200_covered": True,
        "finite_leaf_accepted": True,
        "unbounded_parent_solved": False,
        "authorship": "Other live w02 owner; this continuation independently reviewed source, actual CI artifact, and merged bytes.",
        "audit_does_not_replace_kernel": True,
    }
    (root / "INDEPENDENT_AUDIT.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
