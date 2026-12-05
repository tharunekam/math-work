"""Collect check results, timings and declared coverage in a single pilot receipt."""

import argparse
import json
import re
from pathlib import Path

from stage_pilot import AUDIT, sha256


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def approved_audit(output, declarations):
    for name in declarations:
        pattern = rf"'({re.escape(name)})' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        found = re.search(pattern, output)
        if not found:
            return False
        axioms = {entry.strip() for entry in (found.group(2) or "").split(",") if entry.strip()}
        if not axioms.issubset(ALLOWED_AXIOMS):
            return False
    return True


def collect(results):
    pilot = json.loads((results / "pilot-input.json").read_text())
    helper = results / "helper-receipt.json"
    report = json.loads(helper.read_text()) if helper.is_file() else {}
    timings = []
    for path in sorted((results / "timings").glob("*.command.json")):
        stats = path.with_name(path.name.replace(".command.json", ".resource.txt"))
        raw = stats.read_text(errors="replace") if stats.exists() else ""
        metrics = dict(line.split("=", 1) for line in raw.splitlines() if "=" in line)
        timings.append({"command": json.loads(path.read_text()), **metrics})
    files = report.get("files", {})
    checked = {}
    for module in AUDIT:
        filename = module + ".lean"
        entry = files.get(filename, {})
        passed = (
            entry.get("passed") is True
            and entry.get("sha256") == pilot["sha256"][filename]
            and entry.get("compile", {}).get("exit") == 0
            and entry.get("audit", {}).get("exit") == 0
            and approved_audit(entry.get("audit", {}).get("output", ""), AUDIT[module])
        )
        checked[filename] = {"passed_and_hash_matches": passed, "declarations": AUDIT[module]}
    identity = all(
        pilot.get(key) is not None and report.get(key) == pilot[key]
        for key in ["commit", "formal_conjectures", "mathlib"]
    )
    result = {
        **pilot,
        "helper_receipt_sha256": sha256(helper) if helper.is_file() else None,
        "files": checked, "measurements": timings,
        "checker_identity_matches": identity,
        "pilot_passed": identity and all(file["passed_and_hash_matches"] for file in checked.values()),
        "full_prefix_verified": False,
    }
    (results / "pilot-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    if not result["pilot_passed"]:
        raise SystemExit("Pilot failed or checker receipt incomplete. See logs and source hashes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    collect(parser.parse_args().results.resolve())
