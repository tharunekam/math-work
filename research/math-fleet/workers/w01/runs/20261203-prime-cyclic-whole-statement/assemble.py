"""Build the standalone research file from the archive and the two adjacent modules."""

import argparse
import hashlib
import json
from pathlib import Path


PROOF_SHA256 = "acb05b20319ad0c1fb6e79613a6e0e9b9784674ab2f9e47246a50f00e7f8eca3"
AUDIT = b"""
/- Standalone verification commands for the research candidate and its guard. -/
#print axioms PrimeCyclicCandidate.noLowerBound
#print axioms PrimeCyclicCandidateGuard.exactStatement
#eval Lean.versionString
"""


def identity(content):
    return {"bytes": len(content), "sha256": hashlib.sha256(content).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive-proof", type=Path, help="path to the unchanged PrimeCyclic.lean")
    proof_path = parser.parse_args().archive_proof
    directory = Path(__file__).resolve().parent
    if proof_path is None:
        proof_path = next(
            (ancestor / "research/mo512339/PrimeCyclic.lean"
             for ancestor in directory.parents
             if (ancestor / "research/mo512339/PrimeCyclic.lean").is_file()),
            None,
        )
    if proof_path is None:
        parser.error("pass --archive-proof when running outside the archive repository")
    original = proof_path.read_bytes()
    if identity(original)["sha256"] != PROOF_SHA256:
        raise SystemExit("The archived proof differs from the historical run input.")
    sources = {"research/mo512339/PrimeCyclic.lean": identity(original)}
    pieces = [original]
    for filename, module in (
        ("PrimeCyclicCandidate.lean", "MO512339PrimeCyclicProof"),
        ("PrimeCyclicCandidateGuard.lean", "PrimeCyclicCandidate"),
    ):
        content = (directory / filename).read_bytes()
        first_line, newline, remainder = content.partition(b"\n")
        if newline != b"\n" or first_line != f"import {module}".encode("ascii"):
            raise SystemExit(f"Unexpected module import in {filename}.")
        sources[filename] = {**identity(content), "removed_line": f"import {module}"}
        pieces.append(remainder)
    pieces.append(AUDIT)
    combined = b"".join(pieces)
    output = directory / "PrimeCyclicCombined.lean"
    output.write_bytes(combined)
    manifest = {
        "recipe": "Concatenate the complete archived proof, then each research module with only its first import line (including its LF) removed, then the audit suffix.",
        "encoding": "UTF-8; byte-preserving concatenation",
        "sources_in_order": sources,
        "audit_suffix": AUDIT.decode("ascii"),
        "output": {"filename": output.name, **identity(combined)},
        "scope": "Content identity only. Compiler and catalog verdicts require separate evidence.",
    }
    (directory / "assembly-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
