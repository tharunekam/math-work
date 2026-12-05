"""Audit the #print axioms messages from a checked Erdős 7 research helper."""

import json
from pathlib import Path
import re
import sys


PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
COMMAND = re.compile(r"\s*#print\s+axioms\s+(\S+)\s*(?:--.*)?")
REPORT = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
)


def audit(directory: Path, source_name: str) -> dict:
    source = (directory / source_name).read_text()
    expected = {}
    for number, line in enumerate(source.splitlines(), start=1):
        command = COMMAND.fullmatch(line)
        if command:
            expected[number] = command[1].removeprefix("_root_.")
    if not expected:
        raise ValueError("the source must include #print axioms for the checked helpers")

    checked = {}
    for raw in (directory / "stdout.jsonl").read_text().splitlines():
        msg = json.loads(raw)
        if msg["severity"] in ("error", "warning"):
            raise ValueError("Lean reported an error or warning; see stdout.jsonl")
        number = msg.get("pos", {}).get("line")
        if number not in expected or msg["severity"] != "information":
            continue
        report = REPORT.fullmatch(msg["data"].strip())
        if not report:
            raise ValueError(f"unrecognized axiom report on line {number}")
        name = report[1]
        if name != expected[number] and not name.endswith("." + expected[number]):
            raise ValueError(f"unexpected declaration on line {number}: {name}")
        axioms = {v.strip() for v in (report[2] or "").split(",") if v.strip()}
        if axioms - PERMITTED:
            raise ValueError(f"{name} uses unapproved axioms: {sorted(axioms - PERMITTED)}")
        checked[number] = {"declaration": name, "axioms": sorted(axioms)}
    if expected.keys() != checked.keys():
        raise ValueError(f"missing reports on lines {sorted(expected.keys() - checked.keys())}")
    return {"source": source_name, "helper_axiom_reports": [checked[n] for n in sorted(checked)]}


if __name__ == "__main__":
    result_dir = Path(sys.argv[1])
    result = json.dumps(audit(result_dir, sys.argv[2]), ensure_ascii=False, indent=2)
    (result_dir / "axioms.json").write_text(result + "\n")
    print(result)
