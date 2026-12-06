"""Check the priority original zero boundary together with its generic transport."""
import argparse
import hashlib
import json
import os
from pathlib import Path

import check_zero_transport

ROOT = "MathFleet.W406.Certified.Boundary4922"


def source_record(native, relative):
    data = (native / relative).read_bytes()
    return {
        "path": relative,
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
        "bytes": len(data),
    }


def prepare(native, trees):
    profile = json.loads(trees.read_text())
    if len(profile) != 1 or any(profile[0].get(key) != value for key, value in
        (("index", 4922), ("nodes", 677), ("modules", 7), ("blocks", 1))):
        raise ValueError("The generated priority tree differs from the verified plan")
    manifest_path = native / "zero-transport-source-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    audit = "MathFleet/W406/ZeroTransportAudit.lean"
    root_modules = [
        "MathFleet/W406/Certified/Boundary4922Block0000.lean",
        "MathFleet/W406/Certified/Boundary4922.lean",
    ]
    original_audit = (native / audit).read_text()
    updated_audit = ("import " + ROOT + "\n" + original_audit +
                     "\n#print axioms " + ROOT + "\n")
    (native / audit).write_text(updated_audit)
    manifest["sources"] = [row for row in manifest["sources"] if row["path"] != audit]
    manifest["sources"].extend(source_record(native, path) for path in root_modules + [audit])
    core = "MathFleet/W114/ZeroThree.lean"
    manifest["compile_order"] = (
        [core] + root_modules + [path for path in manifest["compile_order"] if path not in {core, audit}] + [audit]
    )
    manifest["priority_root"] = profile[0]
    manifest["source_commit"] = os.environ["SOURCE_COMMIT"]
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def main(native, results, lean, trees):
    prepare(native, trees)
    check_zero_transport.THEOREMS = (*check_zero_transport.THEOREMS, ROOT)
    receipt = check_zero_transport.main(native, results, lean)
    receipt["scope"] = (
        "Original zero root 4922 with 677 checked states, both evaluator equalities, "
        "and the generic original Valid transport."
    )
    receipt["source_commit"] = os.environ["SOURCE_COMMIT"]
    receipt["formal_conjectures_pin"] = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    receipt["mathlib_pin_for_final_assembly"] = "0df444a360eaa60ab8c11dca51a86af692955474"
    receipt["imports"] = "These intermediate modules use Init and the explicitly listed generated modules."
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt["exit"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("trees", type=Path)
    args = parser.parse_args()
    raise SystemExit(main(args.native, args.results, args.lean, args.trees))
