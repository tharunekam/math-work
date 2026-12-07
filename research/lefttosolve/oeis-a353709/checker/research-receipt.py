#!/usr/bin/env python3
"""Validate the evidence for this research compile and write a JSON receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy


AUDIT = runpy.run_path(str(Path(__file__).with_name("make-audit.py")))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"^'([A-Za-z_][A-Za-z0-9_.']*)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
)


def read_exit(path):
    value = path.read_text(encoding="ascii").strip()
    if not re.fullmatch(r"(?:0|[1-9][0-9]{0,2})", value) or int(value) > 255:
        raise ValueError(f"invalid exit status in {path.name}")
    return int(value)


def check_messages(path, report_lines, problems):
    reports = {}
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            message = json.loads(line, object_pairs_hook=AUDIT["unique_keys"])
        except ValueError as exc:
            problems.append(f"invalid Lean JSON at line {number}: {exc}")
            continue
        if not isinstance(message, dict) or not isinstance(message.get("data"), str):
            problems.append(f"invalid Lean message at line {number}")
            continue
        data = message["data"].strip()
        severity = message.get("severity")
        if severity not in ("information", "warning"):
            problems.append(f"Lean diagnostic at line {number} ({severity!r}): {data}")
            continue
        match = AXIOM_REPORT.fullmatch(data)
        if not match or match[1] not in report_lines:
            continue
        name = match[1]
        if name in reports:
            problems.append(f"duplicate axiom report for {name}")
            continue
        position = message.get("pos")
        if (severity != "information" or not isinstance(position, dict)
                or position.get("line") != report_lines[name]
                or Path(str(message.get("fileName", ""))).name != "GreedyPriorityAudit.lean"):
            problems.append(f"axiom report for {name} did not come from its audit command")
            continue
        body = match[2]
        axioms = [item.strip() for item in body.split(",")] if body else []
        reports[name] = axioms
        if len(axioms) != len(set(axioms)) or not set(axioms) <= ALLOWED_AXIOMS:
            problems.append(f"invalid or disallowed axioms for {name}: {axioms!r}")
    for name in report_lines.keys() - reports.keys():
        problems.append(f"missing axiom report for {name}")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    results = parser.parse_args().results
    problems = []
    receipt = {
        "kind": "research_lemma_compile",
        "target": "oeis-a353709",
        "full_root_accepted": False,
        "official_tools_check_sh_run": False,
        "kernel_compile_success": False,
        "axioms_allowed": False,
        "compiler_rc": None,
        "research_rc": None,
        "declarations": [],
        "axioms": {},
        "problems": problems,
    }
    try:
        receipt["research_rc"] = read_exit(results / "research.exit")
        receipt["compiler_rc"] = read_exit(results / "lean.exit")
        if receipt["research_rc"] != 0 or receipt["compiler_rc"] != 0:
            problems.append("the research runner or Lean compiler returned nonzero")
        commit = (results / "evidence-commit.txt").read_text(encoding="ascii").strip()
        if not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise ValueError("invalid evidence commit")
        receipt["evidence_commit"] = commit
        manifest = AUDIT["read_manifest"](results / "manifest.json")
        receipt["declarations"] = manifest["declarations"]
        source = (results / "GreedyPriority.lean").read_bytes()
        receipt["source_sha256"] = hashlib.sha256(source).hexdigest()
        expected, report_lines = AUDIT["build_audit"](source, manifest)
        audit = (results / "GreedyPriorityAudit.lean").read_bytes()
        receipt["audit_sha256"] = hashlib.sha256(audit).hexdigest()
        if audit != expected:
            problems.append("audit source differs from the original and its expected appendix")
        stderr = (results / "lean-stderr.log").read_bytes()
        receipt["stderr_bytes"] = len(stderr)
        receipt["stderr_sha256"] = hashlib.sha256(stderr).hexdigest()
        before_reports = len(problems)
        receipt["axioms"] = check_messages(results / "lean-messages.jsonl", report_lines, problems)
        receipt["axioms_allowed"] = len(problems) == before_reports
    except (OSError, ValueError) as exc:
        problems.append(str(exc))
    receipt["success"] = receipt["kernel_compile_success"] = not problems
    output = json.dumps(receipt, indent=2) + "\n"
    (results / "research-receipt.json").write_text(output, encoding="utf-8")
    print(output, end="")
    return 0 if receipt["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
