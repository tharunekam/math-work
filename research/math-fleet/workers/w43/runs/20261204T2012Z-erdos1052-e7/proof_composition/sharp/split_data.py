#!/usr/bin/env python3
"""Move exact pure declarations into light data modules after a passing pilot.

The original verified source/receipt bytes are preserved before any mutation.
All mathematical theorem bodies remain in their original soundness modules.
Run only under the parent agent's coordinated source-edit window.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re


EXPECTED = {
    "SevenHigh": {"subProdsLe", "comp", "opens", "succProd", "memB", "upOkA", "upOk",
                  "ledgerLeftA", "ledgerLeft", "reserveOk", "powerRange", "seedResidues",
                  "allowedPowers", "rangeCandidates", "fastSkip", "firstAt", "noOpen",
                  "possibleRoots", "anchorCut", "threeCut", "twoCut", "precProd",
                  "classWeights", "sharpOk", "SharpCert", "sharpCheck"},
    "SevenFixed": {"subProdsLe", "comp", "opens", "succProd", "memB", "upOkA", "upOk",
                   "ledgerLeftA", "ledgerLeft", "powerRange", "seedResidues", "rangeCandidates",
                   "fastSkip", "firstAt", "noOpen", "possibleRoots", "anchorCut", "threeCut",
                   "twoCut", "precProd", "classWeights", "sharpOk", "SharpCert", "sharpCheck"},
}


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true",
                        help="Apply the already-authorized split after preserving verified originals")
    options = parser.parse_args()
    root = Path(__file__).resolve().parent
    optimized = root.parents[1] / "optimized"
    pilot_path = root / "data.pilot.receipt.json"
    pilot = json.loads(pilot_path.read_text())
    if pilot["fixture_nodes"] != 15:
        raise ValueError("Unexpected baseline fixture")
    if options.apply and pilot["status"] != "PASS":
        raise ValueError("The data-only pilot must pass before modifying original proof modules")
    snapshot = root / "baseline_sources"
    staged = root / "prepared_split"
    plans = []
    # Validate every original first; no mutation is made on a partial match.
    for module, expected in EXPECTED.items():
        source = optimized / (module + ".lean")
        receipt_path = optimized / (module + ".compile.receipt.json")
        frozen_source, frozen_receipt = snapshot / source.name, snapshot / receipt_path.name
        raw = frozen_source.read_bytes() if frozen_source.exists() else source.read_bytes()
        receipt_raw = frozen_receipt.read_bytes() if frozen_receipt.exists() else receipt_path.read_bytes()
        receipt = json.loads(receipt_raw)
        if receipt["exit_code"] != 0 or receipt["source_sha256"] != sha_bytes(raw):
            raise ValueError("Original source does not match its passing receipt: " + module)
        lines = raw.decode().splitlines(keepends=True)
        spans = []
        for i, line in enumerate(lines):
            match = re.match(r"^(def|inductive) (\w+)\b", line)
            if match and match.group(2) in expected:
                end = i + 1
                while end < len(lines) and (not lines[end].strip() or lines[end][0].isspace()):
                    end += 1
                body = "".join(lines[i:end]).rstrip() + "\n"
                spans.append((i, end, match.group(2), body))
        if {name for _, _, name, _ in spans} != expected or len(spans) != len(expected):
            raise ValueError("Pure declaration inventory changed: " + module)
        data_module = module + "Data"
        header = ("import SevenArith\nimport FermatCore\n\n/-!\n"
                  f"# Executable definitions for {module}\n\n"
                  "Moved without changing declaration bodies from the verified source\n"
                  f"SHA-256 {sha_bytes(raw)}. Original adaptation credits\n"
                  "@nocluetoday's PR #52334, head 437342f54bc5f1b4e2771b7175215298c7bbe742.\n"
                  "The mathematical soundness theorems remain in the companion module.\n"
                  "-/\n\nset_option autoImplicit false\n\n"
                  "local notation \"ℕ\" => Nat\n\nnamespace " + module + "\n\n")
        data_source = header + "\n".join(body for _, _, _, body in spans) + "\nend " + module + "\n"
        for name in ("SharpCert", "sharpCheck"):
            data_source += "\n#print axioms " + module + "." + name + "\n"
        proof_lines = list(lines)
        for start, end, _, _ in reversed(spans):
            del proof_lines[start:end]
        proof_source = "".join(proof_lines)
        anchor = "import SevenArith\n"
        if proof_source.count(anchor) != 1:
            raise ValueError("Unexpected import header: " + module)
        proof_source = proof_source.replace(anchor, anchor + "import " + data_module + "\n", 1)
        if source.read_bytes() not in (raw, proof_source.encode()):
            raise ValueError("Current mathematical source is neither the frozen baseline nor its exact extraction: " + module)
        plans.append({"module": module, "raw": raw, "receipt_raw": receipt_raw,
                      "source_path": source, "receipt_name": receipt_path.name,
                      "data_name": data_module + ".lean", "data_source": data_source,
                      "proof_source": proof_source,
                      "declarations": [{"name": name, "body_sha256": sha_bytes(body.encode()),
                                        "body_bytes": len(body.encode())} for _, _, name, body in spans]})
    snapshot.mkdir(exist_ok=True)
    staged.mkdir(exist_ok=True)
    for plan in plans:
        for name, data in ((plan["module"] + ".lean", plan["raw"]),
                           (plan["receipt_name"], plan["receipt_raw"])):
            destination = snapshot / name
            if destination.exists() and destination.read_bytes() != data:
                raise ValueError("Refusing to overwrite a different frozen baseline: " + name)
            destination.write_bytes(data)
        (staged / plan["data_name"]).write_text(plan["data_source"])
        (staged / (plan["module"] + ".lean")).write_text(plan["proof_source"])
    if options.apply:
        for plan in plans:
            (optimized / plan["data_name"]).write_text(plan["data_source"])
            plan["source_path"].write_text(plan["proof_source"])
    manifest = {
        "status": "APPLIED_UNVERIFIED" if options.apply else "PREPARED_UNVERIFIED",
        "pilot_receipt_sha256": sha_bytes(pilot_path.read_bytes()),
        "script_sha256": sha_bytes(Path(__file__).read_bytes()),
        "mathematical_theorem_bodies_changed": False,
        "plans": [{"module": p["module"], "original_source_sha256": sha_bytes(p["raw"]),
                   "original_receipt_sha256": sha_bytes(p["receipt_raw"]),
                   "data_source_sha256": sha_bytes(p["data_source"].encode()),
                   "soundness_source_sha256": sha_bytes(p["proof_source"].encode()),
                   "declarations": p["declarations"]} for p in plans],
        "lean_verified_after_split": False,
    }
    (root / "data_split.manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": manifest["status"], "moved_declarations": sum(len(p["declarations"]) for p in plans)}, indent=2))


if __name__ == "__main__":
    main()
