#!/usr/bin/env python3
"""Assemble exact same-project source and guard bytes; no Lean or remote actions."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPOSITORY = "tharunekam/open-math-agents"
BASE = "research/math-fleet/workers/w03/runs/20261130T035409Z/integrality"
PARTITION_COMMIT = "b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9"
COEFFICIENT_COMMIT = "da298770659cb7a3bd008fc5c3e59f0b42dc7c3f"
UNITS_COMMIT = "da298770659cb7a3bd008fc5c3e59f0b42dc7c3f"
SOURCE_PARTS = [
    {"name": "PartitionContributionParity.lean", "commit": PARTITION_COMMIT,
     "path": BASE + "/partition-contribution/PartitionContributionParity.lean",
     "sha256": "572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c",
     "git_blob": "015be35ffc33f8cecf24ac7998daf28d86ef3d9e", "removed_prefix": ""},
    {"name": "FiniteCoefficientExpansion.lean", "commit": COEFFICIENT_COMMIT,
     "path": BASE + "/finite-coefficient/attempt-2/FiniteCoefficientExpansion.lean",
     "sha256": "008617d5051e9e4cdbe8c9e65d25b5a0028170eb571125737a848b8b1f17f4fc",
     "git_blob": "937e9f3e8fb1888db549ef92c1f98da0f2f5060b", "removed_prefix": "import Mathlib\n"},
    {"name": "IndexedPartitionTail.lean", "commit": None,
     "path": "components/IndexedPartitionTail.lean",
     "sha256": "28e485987c6e2d0d189f5740575bbf466833de4a0527add62c008f10851850c2",
     "git_blob": "089ff1cc5a003895d2d8aeb5c9ecc363fbdbc633", "removed_prefix": ""},
    {"name": "FiniteProductParityTail.lean", "commit": None,
     "path": "components/FiniteProductParityTail.lean",
     "sha256": "7e527261836fe1c377a10679126f5e6bd4d4ccd869172907b63936a1515570f2",
     "git_blob": "b5032ecf1f307775f2bcbfb6c3e8c83b7685461a", "removed_prefix": ""},
    {"name": "NormalizedCyclotomicUnits.lean", "commit": UNITS_COMMIT,
     "path": BASE + "/cyclotomic-units/attempt-2/NormalizedCyclotomicUnits.lean",
     "sha256": "bc63dcc15b96b01f4630ab7b307aa319f4145cdf20c585ef27ac8c479a4119c5",
     "git_blob": "e3262ee68fdda65499e5f46312d0c01617306f26", "removed_prefix": "import Mathlib\n"},
]
GUARD_PARTS = [
    {"name": "FiniteCoefficientExpansionGuard.lean", "commit": COEFFICIENT_COMMIT,
     "path": BASE + "/finite-coefficient/attempt-2/FiniteCoefficientExpansionGuard.lean",
     "sha256": "6e10ca2be30cc4b2cec6f982a12d5ca5d5be09783528e536996413806dab63d8",
     "git_blob": "ae44c90bdfd17f808cfe30f802a5339dbd956cf8"},
    {"name": "IndexedPartitionGuard.lean", "commit": None,
     "path": "components/IndexedPartitionGuard.lean",
     "sha256": "69eb800f139b3ac5aba52643762bd275c8fe2f54f52af632f7e49d1d107197f4",
     "git_blob": "2a5c6f204259a816d911198ebbbcf5bb978291b8"},
    {"name": "FiniteProductParityGuard.lean", "commit": None,
     "path": "components/FiniteProductParityGuard.lean",
     "sha256": "f57242f4a0e0c4fea61ba7fb11ea60d5a27256b3cb71ad35c4e3f2253de010b4",
     "git_blob": "b103b7ee6bb8858fc66a1842e36aa6be91da5c3b"},
    {"name": "NormalizedCyclotomicUnitsGuard.lean", "commit": UNITS_COMMIT,
     "path": BASE + "/cyclotomic-units/attempt-2/NormalizedCyclotomicUnitsGuard.lean",
     "sha256": "2a28a611ef08d0607b6579a2b4c4602f032642c2207407fe108962af45af1e92",
     "git_blob": "d24c52f70e607a54f674d393bfd9b51b95edd0e0"},
]
THEOREMS = [
    "A086811Review.coeff_prod_finite_monomial_sum",
    "A086811Review.coeff_symmetrized_finite_product",
    "A086811Review.symmetrizedContribution_filter_pos",
    "A086811Review.indexed_partition_contribution_weighted_sum_even",
    "A086811Review.finite_product_coefficient_weighted_sum_even",
    "A086811Review.normalizedCyclotomicUnit_eq_moebius_product",
    "A086811Review.normalizedCyclotomic_series_eq_moebius_product",
    "A086811Review.normalizedCyclotomicUnit_coeff_eq",
    "A086811Review.oneSubPowUnit_coe_of_pos",
]


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def assemble(parts, source):
    output, records = b"", []
    for part in parts:
        raw = (HERE / "components" / part["name"]).read_bytes()
        ids = identity(raw)
        if any(ids[key] != part[key] for key in ("sha256", "git_blob")):
            raise ValueError("component identity mismatch: " + part["name"])
        prefix = part.get("removed_prefix", "").encode()
        if not raw.startswith(prefix) or not raw.endswith(b"\n"):
            raise ValueError("unexpected component boundary: " + part["name"])
        body = raw[len(prefix):]
        if output:
            if source:
                output += ("\n/- BEGIN exact component " + part["name"] + " -/\n").encode()
            else:
                output += b"\n"
        start, line = len(output), output.count(b"\n") + 1
        output += body
        records.append({**part, "repository": REPOSITORY, "raw_bytes": len(raw),
                        "body_bytes": len(body), "body_sha256": identity(body)["sha256"],
                        "body_byte_start": start, "body_byte_end_exclusive": len(output),
                        "body_first_line": line})
    for part in records:
        raw = (HERE / "components" / part["name"]).read_bytes()
        body = raw[len(part.get("removed_prefix", "").encode()):]
        if output[part["body_byte_start"]:part["body_byte_end_exclusive"]] != body:
            raise ValueError("embedded component changed: " + part["name"])
    return output, records


def main():
    source, source_records = assemble(SOURCE_PARTS, source=True)
    guard, guard_records = assemble(GUARD_PARTS, source=False)
    if source.count(b"\nimport ") or not source.startswith(b"import Mathlib\n"):
        raise ValueError("source import inventory changed")
    if guard.count(b"example ") != len(THEOREMS):
        raise ValueError("exact guard count changed")
    files = {"FiniteProductParity.lean": source, "FiniteProductParityGuard.lean": guard}
    for name, data in files.items():
        (HERE / name).write_bytes(data)
        if (HERE / name).read_bytes() != data:
            raise ValueError("serialized assembly mismatch: " + name)
    result = {"schema_version": 1, "repository": REPOSITORY,
              "scope": "finite-polynomial parity and exact normalized cyclotomic unit product; their coefficient bridge remains separate",
              "source_components": source_records, "guard_components": guard_records,
              "outputs": [{"path": name, **identity(data)} for name, data in files.items()],
              "selected_new_theorems": THEOREMS, "required_axiom_reports": 18,
              "body_preservation_verified": True, "kernel_checked": False,
              "full_integrality_conjunct_verified": False, "nonnegativity_proved": False}
    (HERE / "ASSEMBLY.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result["outputs"], indent=2))


if __name__ == "__main__":
    main()
