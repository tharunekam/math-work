#!/usr/bin/env python3
"""Assemble exact public same-project dependency bodies; no Lean or remote actions."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEPENDENCIES = [
    {"name": "WeightedDivisorParity.lean", "commit": "2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f",
     "path": "research/math-fleet/workers/w03/runs/20261130T035409Z/integrality/WeightedDivisorParity.lean",
     "sha256": "0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a",
     "git_blob": "84bf55b758fded8cdcc62d16b76a8e1dec6b6b0b", "import": "import Mathlib"},
    {"name": "MissingOddPrime.lean", "commit": "d06251525cb5d593b7674485f152f2745f2ec46b",
     "path": "research/math-fleet/workers/w03/runs/20261130T035409Z/integrality/MissingOddPrime.lean",
     "sha256": "b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37",
     "git_blob": "9959f43e50f602b9ba60e98e1dab60edb100d11e", "import": "import Mathlib"},
    {"name": "ParityPairing.lean", "commit": "0645beacff0bcb7bdd1b0f75597edfd59225ac83",
     "path": "research/math-fleet/workers/w07/verification/ParityPairing.lean",
     "sha256": "d3b204b9b6fe8c2dc2cc8b9c8ccea470d82c4c7bae80817f85807fbdce956442",
     "git_blob": "f3fd52c41ed1b9d565d820d1bd72fe672c837878", "import": "import Mathlib"},
    {"name": "PartitionAlgebra.lean", "commit": "0645beacff0bcb7bdd1b0f75597edfd59225ac83",
     "path": "research/math-fleet/workers/w07/verification/PartitionAlgebra.lean",
     "sha256": "09fc91f667712ca8798f4b1e64404c7da7a1882c928c60c8964bd991a8db16cd",
     "git_blob": "8b457f7ac8e3f4bde0737bfb158d533ad11592b2", "import": "import ParityPairing"},
]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    assembled = b"import Mathlib\n\n/-!\nStandalone partition-contribution parity candidate.\nAll embedded dependency bodies retain their immutable source bytes.\nCreation-time status comments inside them are historical, not this run's verdict.\nSee ASSEMBLY.json and INTERFACE.md for identities and exact scope.\n-/\n"
    records = []
    for dep in DEPENDENCIES:
        raw = (HERE / "components" / dep["name"]).read_bytes()
        if sha256(raw) != dep["sha256"] or blob(raw) != dep["git_blob"]:
            raise ValueError("dependency identity mismatch: " + dep["name"])
        first, separator, body = raw.partition(b"\n")
        if not separator or first.decode() != dep["import"] or not body.endswith(b"\n"):
            raise ValueError("unexpected dependency import/boundary: " + dep["name"])
        assembled += ("\n/- BEGIN immutable dependency " + dep["name"] + " at " + dep["commit"] + " -/\n").encode()
        offset = len(assembled)
        first_line = assembled.count(b"\n") + 1
        assembled += body
        records.append({**dep, "repository": "tharunekam/open-math-agents", "raw_bytes": len(raw),
                        "body_sha256": sha256(body), "body_bytes": len(body),
                        "body_byte_start": offset, "body_byte_end_exclusive": len(assembled),
                        "body_first_line": first_line, "removed_prefix": first.decode() + "\n"})
        assembled += ("/- END immutable dependency " + dep["name"] + " -/\n").encode()
    tail = (HERE / "PartitionContributionTail.lean").read_bytes()
    assembled += b"\n/- BEGIN new partition-contribution arithmetic -/\n"
    tail_start = len(assembled)
    tail_first_line = assembled.count(b"\n") + 1
    assembled += tail
    output = HERE / "PartitionContributionParity.lean"
    output.write_bytes(assembled)
    # Verify the serialized output, including every original dependency body.
    actual = output.read_bytes()
    for dep in records:
        body = (HERE / "components" / dep["name"]).read_bytes().split(b"\n", 1)[1]
        if actual[dep["body_byte_start"]:dep["body_byte_end_exclusive"]] != body:
            raise ValueError("embedded body changed: " + dep["name"])
    if actual[tail_start:] != tail:
        raise ValueError("new tail changed during assembly")
    manifest = {"schema_version": 1, "repository": "tharunekam/open-math-agents",
                "scope": "new composition with unchanged dependency bodies; no kernel result inferred",
                "dependencies": records,
                "tail": {"path": "PartitionContributionTail.lean", "sha256": sha256(tail),
                         "bytes": len(tail), "byte_start": tail_start, "first_line": tail_first_line},
                "output": {"path": output.name, "bytes": len(actual), "sha256": sha256(actual), "git_blob": blob(actual)},
                "body_preservation_verified": True,
                "selected_new_theorems": ["A086811Review.mobiusQuotient_mul_prime",
                                          "A086811Review.mobiusQuotient_eq_zero_of_sq_dvd",
                                          "A086811Review.partition_contribution_weighted_sum_even"],
                "kernel_checked": False, "full_integrality_conjunct_verified": False,
                "nonnegativity_proved": False, "remote_mutations": False}
    (HERE / "ASSEMBLY.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    print(json.dumps(manifest["output"], indent=2))


if __name__ == "__main__":
    main()
