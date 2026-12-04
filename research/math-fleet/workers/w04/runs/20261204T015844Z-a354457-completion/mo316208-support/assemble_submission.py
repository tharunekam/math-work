"""Assemble the exact original target only after all 48 real bases exist.

This prepares a candidate for the unmodified upstream checker.  It does not
claim that the resulting candidate is accepted, and emits nothing for a partial
cap or an incomplete set of bases.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
MANIFEST_SHA = "6a4babf4218bc4855a54c31cf733e627fa2aadce76984d3bfad0efbc75f32e42"
PREFIX_SHA = "c481fead4c0456f2860e1f51eb4fbbcf2b6e43ee4047e93da7f42493b6d9c1b7"
GUARD_SHA = "4b1fc6c5bd3943420190d3dc415fb02e5b6ea8d88fc381ee83ced67e349a10fc"
ORDER = [
    "frozen-0123/Subdivide.lean", "frozen-0123/Lift48.lean",
    "frozen-0123/Cover48.lean", "frozen-0123/Path48.lean",
    "frozen-0123/CapIdentities.lean", "frozen-0123/ObjectiveCore.lean",
    "frozen-0123/CapPoles.lean", "frozen-0123/CapAdapter.lean",
    "frozen-0123-supplement/Raw48.lean",
    "frozen-0123-supplement/Objective48.lean",
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("promotion", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    receipt = json.loads((args.promotion / "receipt.json").read_text())
    assert receipt.get("promotable_high_cap") is True, "no promotable upper cap"
    assert receipt.get("actual_orbit_bases") == 48 and not receipt.get("missing_bases"), "missing real base paths"
    generated = args.promotion / "Generated48.lean"
    assert digest(generated) == receipt["generated_lean_sha256"]
    records = json.loads((args.promotion / "orbits.json").read_text())
    assert len(records) == 48 and all(records)
    manifest_path = ROOT / "assembly_input/manifest.json"
    assert digest(manifest_path) == MANIFEST_SHA
    manifest = json.loads(manifest_path.read_text())
    assert manifest["owner_commit"] == "302e8759166e292496f59bc82d2e23027ff908be"
    source_rows = {row["path"]: row for row in manifest["files"]}
    parts = []
    for rel in ORDER:
        p = ROOT / "assembly_input" / rel
        assert digest(p) == source_rows[rel]["sha256"]
        parts.append((rel, p))
    prefix, guard = ROOT / "prefix/Prefix258.lean", ROOT / "review/PrefixObjectiveGuard.lean"
    assert digest(prefix) == PREFIX_SHA and digest(guard) == GUARD_SHA
    parts += [("Prefix258.lean", prefix), ("PrefixObjectiveGuard.lean", guard), ("Generated48.lean", generated)]
    local_modules = {Path(name).stem for name, _ in parts}
    imports = ["OMAStatements.S_mo_316208"]
    bodies = []
    for name, path in parts:
        body = []
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                module = line.removeprefix("import ").strip()
                if module not in local_modules and module not in imports:
                    imports.append(module)
            else:
                body.append(line)
        bodies.append(f"\n/- Source component: {name}; SHA256 {digest(path)}. -/\n" + "\n".join(body))
    header = "\n".join("import " + name for name in imports)
    attribution = """
/-!
MO316208, original all-n statement of Zhi-Wei Sun (2018).
Statement formalization: @jagraj28. Construction and generic 48-step Lean
framework: the existing w09 work at math-work commit
302e8759166e292496f59bc82d2e23027ff908be. Finite-path search builds on the
existing w09/@romius approach. This file joins that framework to the checked
w04 finite prefix and the concrete 48 cap certificates bound in the manifest.
No source-statement placeholder is copied into this proof.
-/
"""
    target = """

theorem OMA.solution : type_of% @OMA.S_mo_316208.main := by
  exact MO316208Lift.all_raw (start := 258)
    MO316208Prefix258.Integration.prefix_for_owner
    MO316208Lift.Generated.records
    MO316208Lift.Generated.verified

#print axioms OMA.solution
"""
    text = header + "\n" + attribution + "\n".join(bodies) + target
    # The archived statement contains its original placeholder.  It is never
    # selected in ORDER; only the canonical statement module is imported.
    assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b", text)
    assert len(text.encode()) <= 524288, "official size limit exceeded"
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(text)
    result = {
        "target": "proofs/mo-316208.lean", "candidate_sha256": digest(args.out),
        "bytes": args.out.stat().st_size, "assembler_sha256": digest(Path(__file__)),
        "promotion_receipt_sha256": digest(args.promotion / "receipt.json"),
        "source_manifest_sha256": MANIFEST_SHA, "prefix_sha256": PREFIX_SHA,
        "components": [{"name": name, "sha256": digest(path)} for name, path in parts],
        "actual_orbit_bases": 48, "official_checked": False, "canonical_accepted": False,
        "next_commands": ["python3 tools/lint.py proofs/mo-316208.lean data/catalog.json", "tools/check.sh proofs/mo-316208.lean"],
    }
    args.out.with_suffix(".assembly.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))

if __name__ == "__main__":
    main()
