"""Verify a downloaded Lean receipt against the exact Git tree of a research checkout."""

import argparse
import hashlib
import json
from pathlib import Path
import re

PINS = {
    "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def validate(report, configuration, source_bytes, commit):
    if report["commit"] != commit or any(report[k] != v for k, v in PINS.items()):
        raise ValueError("receipt is from a different source or dependency revision")
    lean = report["lean"]
    if lean["exit"] or "version 4.33.1" not in lean["output"] or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in lean["output"]:
        raise ValueError("wrong Lean executable")
    names = [Path(path).name for path in configuration]
    if len(set(names)) != len(names) or set(names) != set(report["files"]):
        raise ValueError("mismatch between configured and received modules")
    passed = {}
    failed = []
    for path, declarations in configuration.items():
        name = Path(path).name
        record = report["files"][name]
        digest = hashlib.sha256(source_bytes(path)).hexdigest()
        if record["sha256"] != digest:
            raise ValueError(f"source hash differs for {name}")
        compiler = record["compile"]
        clean = compiler["exit"] == 0 and not compiler["output"].strip()
        audit = record.get("audit")
        audited = False
        if audit and audit["exit"] == 0:
            lines = [line.strip() for line in audit["output"].splitlines() if line.strip()]
            audited = len(lines) == len(declarations)
            for decl, line in zip(declarations, lines):
                if line == f"'{decl}' does not depend on any axioms":
                    continue
                match = re.fullmatch(r"'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]", line)
                if not match or not set(match[1].split(", ")) <= ALLOWED_AXIOMS:
                    audited = False
        if (clean and audited) != record["passed"]:
            raise ValueError(f"reported pass flag disagrees with compiler and axiom evidence for {name}")
        if clean and audited:
            passed[name] = declarations
        else:
            failed.append(name)
    return {"commit": commit, "verified": passed, "failed": failed,
            "verified_declarations": sum(len(v) for v in passed.values()),
            "all_passed": not failed}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("commit")
    parser.add_argument("--staged", type=Path,
                        help="directory containing the exact pinned sources under their module filenames")
    args = parser.parse_args()
    config = json.loads(args.manifest.read_text())
    def source(path):
        return ((args.staged / Path(path).name) if args.staged else (args.manifest.parent / path)).read_bytes()
    result = validate(json.loads(args.receipt.read_text()), config, source, args.commit)
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result["all_passed"] else 1)
