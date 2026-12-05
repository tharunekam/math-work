"""Verify the original Filz verdict artifact and, when supplied, the archived proof."""

import argparse
import hashlib
import json
from pathlib import Path
import zipfile


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    info = json.loads((directory / "provenance.json").read_bytes())
    archive = directory / "verdict.zip"
    raw = archive.read_bytes()
    sha256 = lambda data: hashlib.sha256(data).hexdigest()
    require("sha256:" + sha256(raw) == info["artifact"]["digest"], "archive digest mismatch")
    require(len(raw) == info["artifact"]["size_in_bytes"], "archive size mismatch")
    with zipfile.ZipFile(archive) as z:
        require(sorted(z.namelist()) == ["pr.txt", "verdict.json"], "unexpected artifact members")
        require(z.read("pr.txt") == b"140472\n", "wrong PR")
        verdict_bytes = z.read("verdict.json")
    require(verdict_bytes == (directory / "verdict.json").read_bytes(), "different verdict bytes")
    require(sha256(verdict_bytes) == info["artifact"]["verdict_sha256"], "verdict digest mismatch")
    verdict = json.loads(verdict_bytes)
    expected = {"file": "proofs/arxiv-1804.07104.lean", "problem": "arxiv-1804.07104",
                "ok": True, "type": "proof", "polarity": "proof", "verdict": "accepted",
                "errors": [], "theorem": "OMA.solution", "target": "type_of% @OMA.S_arxiv_1804_07104.main",
                "decl": "OMA.S_arxiv_1804_07104.main", "prerequisite": "statements/arxiv-1804.07104.lean"}
    require(all(verdict.get(k) == v for k, v in expected.items()), "unexpected checker fields")
    trace = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(verdict["log"].splitlines()[-1] == trace, "axiom trace mismatch")
    proof = info["proof"]
    lookups = proof["revision_lookups"]
    require({r["revision"] for r in lookups} == {
        "b81b605eaea4cb120f454e3af2a89470b1bc5c15", "3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc"
    }, "unexpected tested or merged revision")
    require(all(row["git_blob"] == proof["computed_git_blob"] and row["path"] == verdict["file"]
                for row in lookups), "proof lookup mismatch")
    print("Verified original artifact, PR identifier, accepted verdict and exact axiom trace.")
    if args.proof is not None:
        s = args.proof.read_bytes()
        require(len(s) == proof["byte_count"] and sha256(s) == proof["sha256"], "proof SHA-256 mismatch")
        object_id = hashlib.sha1(b"blob " + str(len(s)).encode() + b"\0" + s).hexdigest()
        require(object_id == proof["computed_git_blob"], "proof Git object mismatch")
        print("Verified proof bytes, SHA-256 and Git object at both recorded revisions.")


if __name__ == "__main__":
    main()
