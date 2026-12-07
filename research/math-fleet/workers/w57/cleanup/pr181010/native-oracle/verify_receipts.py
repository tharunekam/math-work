"""Validate per-file native outputs against the pinned candidate and regenerated Lean declarations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from generate import generated

LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("receipts", type=Path)
    parser.add_argument("--group", type=int, default=8)
    parser.add_argument("--original", action="store_true")
    parser.add_argument("--partial", action="store_true", help="Allow genuinely missing receipt files")
    options = parser.parse_args()
    results = {"proved_rows": [], "checked_enumerations": [], "negative_controls": [],
               "rejected_positive_control": False, "missing_files": []}
    for stem, source in generated(options.candidate, options.group, options.original):
        path = options.receipts / (stem + ".receipt.json")
        if not path.is_file():
            results["missing_files"].append(stem)
            continue
        record = json.loads(path.read_text())
        expected = sha256(source.encode()).hexdigest()
        if record["sha256"] != expected or LEAN not in record["version"]:
            raise ValueError(f"{path}: source or compiler mismatch")
        if record["stderr"]:
            raise ValueError(f"{path}: unexpected standard error")
        output = record["stdout"]
        if stem == "deliberate_false_assertion":
            if record["exit_code"] != 1 or "error: Type mismatch" not in output or "Eq.refl true" not in output:
                raise ValueError(f"{path}: missing rejection of false positive")
            results["rejected_positive_control"] = True
            continue
        declarations = re.findall(r"^#print axioms (\w+)$", source, re.M)
        reports = re.findall(r"^'(\w+)' does not depend on any axioms$", output, re.M)
        if record["exit_code"] != 0 or "error:" in output or "depends on axioms:" in output or reports != declarations:
            raise ValueError(f"{path}: unsuccessful proof, missing axiom report or unapproved axioms")
        if stem.startswith("order"):
            results["proved_rows"].extend(declarations)
        elif stem.startswith("complete_signatures_"):
            results["checked_enumerations"].extend(declarations)
        else:
            results["negative_controls"].extend(declarations)
    if results["missing_files"] and not options.partial:
        raise ValueError(f"Missing {len(results['missing_files'])} receipt files")
    if not options.partial:
        assert len(results["proved_rows"]) == len(set(results["proved_rows"])) == 462
        assert len(results["checked_enumerations"]) == 3 and len(results["negative_controls"]) == 5
        assert results["rejected_positive_control"]
    print(json.dumps(results, indent=2))

if __name__ == "__main__":
    main()
