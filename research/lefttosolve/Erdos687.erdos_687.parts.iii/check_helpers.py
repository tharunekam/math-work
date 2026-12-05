"""Validate W66's helper declarations against Lean's own, position-bound axiom reports."""
import hashlib
import json
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = r"[\w'][\w'.]*"
REPORT = re.compile(rf"'({NAME})' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def expected_reports(source):
    if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by)\b", source):
        raise ValueError("The helper source contains a forbidden declaration or proof placeholder")
    expected = {}
    declarations = []
    for line_number, line in enumerate(source.splitlines(), start=1):
        match = re.fullmatch(rf"\s*#print\s+axioms\s+({NAME})\s*", line)
        if match:
            name = match.group(1)
            if "." not in name or name in expected:
                raise ValueError(f"Expected a unique, qualified declaration at line {line_number}")
            expected[name] = line_number
        declaration = re.search(rf"^\s*(?:theorem|lemma)\s+({NAME})", line)
        if declaration:
            declarations.append(declaration.group(1))
    if not expected or not declarations:
        raise ValueError("Expected theorem declarations and their qualified #print axioms commands")
    for decl in declarations:
        if not any(name == decl or name.endswith("." + decl) for name in expected):
            raise ValueError(f"Missing #print axioms for {decl}")
    if len(declarations) != len(expected):
        raise ValueError("Expected exactly one axiom audit per theorem")
    return expected


def verify(directory, source, expected):
    rc = int((directory / "lean.exit").read_text().strip())
    if rc != 0:
        raise ValueError(f"Lean returned exit status {rc}")
    reports = {}
    for line in (directory / "stdout.jsonl").read_text().splitlines():
        msg = json.loads(line)
        if msg["severity"] != "information":
            raise ValueError(f"Unexpected Lean diagnostic: {msg}")
        report = REPORT.fullmatch(msg["data"].strip())
        if not report:
            continue
        name, body = report.groups()
        if name not in expected or name in reports:
            raise ValueError(f"Unexpected axiom report for {name}")
        if Path(msg["fileName"]).name != "Progress.lean" or msg["pos"]["line"] != expected[name]:
            raise ValueError(f"Axiom report for {name} did not originate from its #print command")
        axioms = [axiom.strip() for axiom in body.split(",")] if body else []
        if not set(axioms) <= ALLOWED:
            raise ValueError(f"Disallowed axioms for {name}: {axioms}")
        reports[name] = axioms
    if set(reports) != set(expected):
        raise ValueError(f"Missing axiom reports: {sorted(set(expected) - set(reports))}")
    receipt = {
        "kind": "helper_kernel_check",
        "problem": "Erdos687.erdos_687.parts.iii",
        "commit": (directory / "evidence-commit.txt").read_text().strip(),
        "formal_conjectures": (directory / "formal-commit.txt").read_text().strip(),
        "lean": (directory / "lean-version.txt").read_text().strip(),
        "command": (directory / "command.txt").read_text().strip(),
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "exit_status": rc,
        "axioms": reports,
        "upstream_root_proved": False,
    }
    output = json.dumps(receipt, indent=2, ensure_ascii=False) + "\n"
    (directory / "helper-receipt.json").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    mode, folder = sys.argv[1:]
    directory = Path(folder)
    source = (directory / "Progress.lean").read_bytes()
    reports = expected_reports(source.decode())
    if mode == "verify":
        verify(directory, source, reports)
    elif mode != "preflight":
        raise ValueError(f"Unknown mode {mode}")
