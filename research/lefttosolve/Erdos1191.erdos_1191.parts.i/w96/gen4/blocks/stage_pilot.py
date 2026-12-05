"""Prepare a pinned witness, kernel sources, and independently computed pilot workload."""

import argparse
import hashlib
import json
import os
import shutil
from pathlib import Path

from generate import generate

ROOT = Path(__file__).resolve().parent
WITNESSES = {
    10: ("D1-H10.json", "832fd9e44b15898788c8d04000a713ca61f97bc3fc66fbeef98c45757fb25aed", 256, 1, 1),
    11: ("five-fourths-H11.json", "3297f189126f932f470876941bd7afdf5c81298ed868356a31c80d2a6013c878", 1024, 5, 4),
    12: ("D2-H12.json", "fbc6dfe39f1d491010ce65e5ddf96eb6a290f66e12feb3adc846c2057eeef29f", 4096, 2, 1),
}
AUDIT = {
    "W69Compact": ["W69Compact.exists_sequence_iff_all_prefixes"],
    "W96ResidueCertificate": ["W96ResidueCertificate.sidon_of_checks"],
    "W96ResidueAssembly": ["W96ResidueCertificate.cover_of_check", "W96ResidueCertificate.sidon_of_interval"],
    "W96GeneratedData": ["W96Generated.covered"],
    "W96GeneratedPilot": ["W96Generated.pilot"],
    "W96GeneratedEndpoints": ["W96Generated.prefix_of_sidon"],
}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_witness(research, horizon):
    filename, expected, *_ = WITNESSES[horizon]
    candidates = sorted(path for path in research.rglob(filename) if sha256(path) == expected)
    if not candidates:
        raise ValueError(f"Could not find exact packet {filename} with SHA-256 {expected}")
    return candidates[0]


def stage(research, compact, horizon, residue, staged, output):
    packet = find_witness(research, horizon)
    _, expected, modulus, numerator, denominator = WITNESSES[horizon]
    data = json.loads(packet.read_text())
    if (data["horizon"], data.get("coefficient_numerator", data.get("coefficient")), data.get("coefficient_denominator", 1)) != (horizon, numerator, denominator):
        raise ValueError("packet metadata does not match the selected horizon")
    staged.mkdir(parents=True)
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(compact, staged / "W69Compact.lean")
    for name in ["W96ResidueCertificate", "W96ResidueAssembly"]:
        shutil.copyfile(ROOT / f"{name}.lean", staged / f"{name}.lean")
    statement = generate(packet, modulus, staged, residue, 32)
    manifest = {f"{module}.lean": names for module, names in AUDIT.items()}
    (staged / "helpers.json").write_text(json.dumps(manifest, indent=2) + "\n")
    marks = data["marks"]
    buckets = [[] for _ in range(modulus)]
    for mark in marks:
        buckets[mark % modulus].append(mark)
    labels = set()
    for low in marks:
        for high in buckets[(low + residue) % modulus]:
            if high <= low:
                continue
            quotient, remainder = divmod(high - low, modulus)
            if remainder != residue or quotient in labels:
                raise ValueError(f"Invalid pilot gap {high-low} at lower mark {low}")
            labels.add(quotient)
    rank_table = [
        {"k": k, "index": 1 << k, "actual": marks[1 << k], "cap": numerator * (k + 1) * 4**k // denominator}
        for k in range(horizon + 1)
    ]
    evidence = {
        "kind": "one-residue-pilot",
        "scope": "coverage of all marks, one residue, and all dyadic caps conditional on full Sidon certification",
        "commit": os.getenv("GITHUB_SHA"),
        "run_id": os.getenv("GITHUB_RUN_ID"),
        "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"),
        "formal_conjectures": os.getenv("FORMAL"),
        "mathlib": os.getenv("MATHLIB"),
        "packet": {"path": str(packet.relative_to(research)), "sha256": expected},
        "horizon": horizon, "rank_statement": statement, "dyadic_ranks": rank_table,
        "marks": len(marks), "modulus": modulus, "checked_residue": residue,
        "positive_gaps_in_residue": len(labels),
        "maximum_bitset_bytes": (max(labels, default=-1) + 8) // 8,
        "positive_gaps_all_residues": len(marks) * (len(marks) - 1) // 2,
        "sha256": {path.name: sha256(path) for path in sorted(staged.iterdir())},
        "generator_sha256": {name: sha256(ROOT / name) for name in ["stage_pilot.py", "generate.py", "endpoints.py", "timed_lake.py"]},
    }
    (output / "pilot-input.json").write_text(json.dumps(evidence, indent=2) + "\n")
    shutil.copytree(staged, output / "sources")
    print(f"H{horizon}: {len(marks)} marks, residue {residue} modulo {modulus}, {len(labels)} positive differences.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("research", type=Path)
    parser.add_argument("compact", type=Path)
    parser.add_argument("horizon", type=int, choices=sorted(WITNESSES))
    parser.add_argument("residue", type=int)
    parser.add_argument("staged", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    stage(args.research.resolve(), args.compact.resolve(), args.horizon, args.residue, args.staged.resolve(), args.output.resolve())
