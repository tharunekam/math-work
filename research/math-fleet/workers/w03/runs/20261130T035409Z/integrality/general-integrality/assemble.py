#!/usr/bin/env python3
"""Assemble exact same-repository dependencies; no Lean or remote operations."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPOSITORY = "tharunekam/open-math-agents"
BASE = "research/math-fleet/workers/w03/runs/20261130T035409Z/integrality"
# Actual checkpoint published and read back by the parent.
COMPONENT_COMMIT = "983d9dfe128cf9366c12c53253beff03a6e43473"
REPAIR_COMPONENT_COMMIT = "c1b6927866f61f3fd9ea8bb7ce9b636074f83081"
SOURCE_PARTS = [
    {"name": "FiniteProductParity.lean", "commit": "f2186a9f4f06462b26ed42fde9238d51ec8f5e8d",
     "path": BASE + "/finite-product/FiniteProductParity.lean",
     "sha256": "9005d17e355eb927b7df4f0c281e294a74d7576d4358caddbf37e198b9ee62e6",
     "git_blob": "0a7e065177ec20032ca8304912d4988ca8037d7a", "removed_prefix": "",
     "prior_kernel_run": 46359815106},
    {"name": "WeightedNormalization.lean", "commit": "e4a884b2acd629840d40532801c87c9a497bd891",
     "path": "research/math-fleet/workers/w07/verification/WeightedNormalization.lean",
     "sha256": "62a40cba9f5d79e0a378d2a3d2d0832dbdd0054a9ded977d9f8a7947f2035344",
     "git_blob": "1b027e6c4c3b5e5211b68415592bf1b8413f1df2", "removed_prefix": "import ParityPairing\n"},
    {"name": "RationalCoefficientCast.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/all-index-integration/reused-interfaces/RationalCoefficientCast.lean",
     "sha256": "f2d179c916743c5724d68aeaa9e5a6233c76010039e43f3f22676e4420f0e475",
     "git_blob": "e68af2d971b6703a7eae959e894a8509c97a5a2a", "removed_prefix": "",
     "original_commit": "4b975a949271ed3f354c75fb25891e224b587d54",
     "original_path": "research/math-fleet/workers/w10/runs/20261130T040152Z/helper-checks/a086811/batch4/RationalIntegrationTail.lean",
     "original_git_blob": "7b89acc77a975335b1b209152543bca70325e868",
     "selection": "Exact first 1375 bytes, containing the two unconditional declarations, followed only by the namespace terminator; the third conditional theorem is excluded."},
    {"name": "PowerSeriesFiniteCoefficients.lean", "commit": REPAIR_COMPONENT_COMMIT,
     "path": BASE + "/power-series-factors/attempt-2/PowerSeriesFiniteCoefficients.lean",
     "sha256": "e0bc5c89322cb7dfb39157e522d81da9898d3019bcd3d94d2b945c019e7e7395",
     "git_blob": "d31fbc134db9fd60738509dcb153e76870fac3e5", "removed_prefix": "import Mathlib\n"},
    {"name": "GeometricInverseTail.lean", "commit": REPAIR_COMPONENT_COMMIT,
     "path": BASE + "/power-series-factors/attempt-2/GeometricInverseTail.lean",
     "sha256": "d4522995ac70af1eb2acdd38375b249a454073c1c2d34ae153b97004bdb2847a",
     "git_blob": "8d5eb9a288cd3abaebac0354231f906c447e5ac9", "removed_prefix": ""},
    {"name": "UnitFactorCoefficientsTail.lean", "commit": REPAIR_COMPONENT_COMMIT,
     "path": BASE + "/power-series-factors/attempt-2/UnitFactorCoefficientsTail.lean",
     "sha256": "c2a2faec03d7963edd030b33c81f33d16922fbf859d5ff0587310f41389fece0",
     "git_blob": "e494fe77ea05b9f369f51c504fce8bd372d0d5d9", "removed_prefix": ""},
    {"name": "CyclotomicCoefficientBridgeTail.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/cyclotomic-coefficients/CyclotomicCoefficientBridgeTail.lean",
     "sha256": "d7a7afb581bfc0e4b68136106aa1f3ce91d809332e9dcb2b30a0a732a87cdb6c",
     "git_blob": "712cca2c4f7b9baca7d5af9334a5f8c20535d96b", "removed_prefix": ""},
    {"name": "GeneralIntegralityTail.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/all-index-integration/GeneralIntegralityTail.lean",
     "sha256": "d7ebc6c8acee0873609f25df906540eb55fb638cd3c5a08444bd0e07d5dd82a4",
     "git_blob": "fc02842c05778702d9775f11343038ae572c63ce", "removed_prefix": ""},
]
GUARD_PARTS = [
    {"name": "PowerSeriesFiniteCoefficientsGuard.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/power-series-factors/PowerSeriesFiniteCoefficientsGuard.lean",
     "sha256": "d695e2a3d19ac67ef7395d54e731ccb56324ba833f3c1818fe362c0bbed881f7",
     "git_blob": "c9aedb4e5b675ff12499cccef459f39c596fba0b"},
    {"name": "GeometricInverseGuard.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/power-series-factors/GeometricInverseGuard.lean",
     "sha256": "f519ed70393eb293f807e271c3a6e79150d645faaacc46a20629f101bbe3f9cb",
     "git_blob": "ddc7563a16dc5da1cdb424af08240613d30bb88b"},
    {"name": "UnitFactorCoefficientsGuard.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/power-series-factors/UnitFactorCoefficientsGuard.lean",
     "sha256": "585c643f8402a845be4b704b0156b9ec58cdca66e39d1328606ecb3bb7877070",
     "git_blob": "af58eb507b63eeed609630c35f07ee25bfe448d2"},
    {"name": "CyclotomicCoefficientBridgeGuard.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/cyclotomic-coefficients/CyclotomicCoefficientBridgeGuard.lean",
     "sha256": "8caf3f610d233c671da18d8e4f8744f34e737427f24bf177b93a1bed6e920220",
     "git_blob": "eb7b5e2bb436b3249a3c240bf32a29f12308d357"},
    {"name": "GeneralIntegralityGuard.lean", "commit": COMPONENT_COMMIT,
     "path": BASE + "/all-index-integration/GeneralIntegralityGuard.lean",
     "sha256": "0d85571e2ddc71a1d875ac3483e68729279de343bb8900f27e5933039e8b89ba",
     "git_blob": "2c6b70307239e85777ae0fc69ad7e85f90ed0e50"},
]
THEOREMS = [
    "A086811Review.powerSeries_product_coefficients_eq",
    "A086811Review.finite_monomial_factor_coeff",
    "A086811Review.coeff_unit_inverse_eq_finite_geometric",
    "A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor",
    "A086811Review.normalizedCyclotomic_coeff_eq_finite_product",
    "A086811Review.cyclotomic_coeff_eq_finite_product",
    "A086811Review.cyclotomic_pair_coeff_eq_finite_products",
    "A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover",
    "A086811Review.cyclotomic_average_is_int_of_prime_cover",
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
            output += (("\n/- BEGIN exact component " + part["name"] + " -/\n").encode()
                       if source else b"\n")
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
    files = {"GeneralIntegrality.lean": source, "GeneralIntegralityGuard.lean": guard}
    for name, data in files.items():
        (HERE / name).write_bytes(data)
        if (HERE / name).read_bytes() != data:
            raise ValueError("serialized assembly mismatch: " + name)
    result = {"schema_version": 1, "repository": REPOSITORY,
              "scope": "exact finite cyclotomic coefficient bridge and rational integrality for n >= 5 under explicit prime coverage",
              "source_components": source_records, "guard_components": guard_records,
              "outputs": [{"path": name, **identity(data)} for name, data in files.items()],
              "selected_new_theorems": THEOREMS, "required_axiom_reports": 18,
              "body_preservation_verified": True, "kernel_checked": False,
              "component_commit": COMPONENT_COMMIT,
              "repaired_component_commit": REPAIR_COMPONENT_COMMIT,
              "repair_of_source_commit": "8e6b971fde2d3825175cf55e0a48ad4f263394b6",
              "failed_run_id": 46361946577,
              "component_provenance_complete": REPAIR_COMPONENT_COMMIT is not None,
              "all_index_catalog_integrality_verified": False,
              "nonnegativity_proved": False}
    (HERE / "ASSEMBLY.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result["outputs"], indent=2))


if __name__ == "__main__":
    main()
