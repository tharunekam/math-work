"""Compile both independent W101 inventories and save their complete Lean transcripts."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workspace", type=Path, required=True)
    parser.add_argument("--column-flow", action="store_true")
    parser.add_argument("--first-boundary", action="store_true")
    parser.add_argument("--local-obstructions", action="store_true")
    args = parser.parse_args()
    top = args.workspace.resolve()
    work, upstream = top / "work", top / "upstream"
    source = work / "research/math-fleet/workers/w101/packing"
    results = top / "results"
    root = top / "modules"
    root.mkdir(exist_ok=True)
    results.mkdir(exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(root), env.get("LEAN_PATH", "")])
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    history = {"lean": version, "sources": {}, "checks": []}
    for checkout in (work, upstream, top / "formal"):
        history[checkout.name] = git("-C", str(checkout), "rev-parse", "HEAD")
    if history["work"] != os.environ["SOURCE_COMMIT"] or history["upstream"] != os.environ["UPSTREAM"]:
        raise ValueError("Unexpected checkout")
    if history["formal"] != os.environ["FCPIN"] or "version 4.33.1" not in version:
        raise ValueError("Unexpected Lean environment")
    if json.loads((upstream / "data/catalog.json").read_text(encoding="utf-8"))["meta"]["upstreamCommit"] != history["formal"]:
        raise ValueError("Canonical catalogue pin changed")

    def copy_input(path):
        history["sources"][str(path.relative_to(top))] = git("hash-object", str(path))
        return path.read_text(encoding="utf-8")

    def check(name, source_text, report_names=()):
        lean = root / (name + ".lean")
        lean.parent.mkdir(parents=True, exist_ok=True)
        lean.write_text(source_text, encoding="utf-8", newline="\n")
        command = ["lean", "-j1", "--root=" + str(root), "-o", str(lean.with_suffix(".olean")), str(lean)]
        if (args.column_flow or args.first_boundary or args.local_obstructions) and report_names:
            command.insert(1, "-DwarningAsError=true")
        log_name = name.replace("/", "_")
        shutil.copyfile(lean, results / (log_name + ".lean"))
        with (results / (log_name + ".log")).open("wb") as output:
            run = subprocess.run(command, cwd=root, env=env, stdout=output, stderr=subprocess.STDOUT)
        transcript = (results / (log_name + ".log")).read_text(encoding="utf-8", errors="replace")
        print(transcript, flush=True)
        reports = {}
        for line in transcript.splitlines():
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
            if match:
                reports[match[1]] = [a.strip() for a in (match[2] or "").split(",") if a.strip()]
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        passed = (run.returncode == 0 and set(report_names) <= reports.keys()
                  and all(set(axioms) <= allowed for axioms in reports.values()))
        row = {"module": name, "command": command, "exit": run.returncode,
               "axioms": reports, "verified": passed, "log": log_name + ".log"}
        history["checks"].append(row)
        (results / "kernel.json").write_text(json.dumps(history, indent=2), encoding="utf-8")
        print("W101_GEOMETRY_KERNEL " + json.dumps(row), flush=True)
        return passed

    if args.local_obstructions:
        canonical = copy_input(upstream / "statements/mo-314229.lean")
        if not check("OMAStatements/S_mo_314229", canonical):
            return 1
        local = copy_input(source / "n52-fusion/ThreeAnchors.lean")
        tail = copy_input(source / "n51-diagonal/MissingHomotheticScale.lean")
        anchor_ok = check("ThreeAnchors", local, ["OblongLocalGeometry.no_three_anchors"])
        tail_ok = check("MissingHomotheticScale", tail, ["MathFleet.W101.Homothetic.missingScale"])
        return 0 if anchor_ok and tail_ok else 1

    if args.column_flow or args.first_boundary:
        canonical = copy_input(upstream / "statements/mo-314229.lean")
        if not check("OMAStatements/S_mo_314229", canonical):
            return 1
        body = copy_input(source / "n52-fusion/ColumnFlow.lean")
        reports = ["OblongColumnFlow.column_load", "OblongColumnFlow.interior_balance"]
        if not check("ColumnFlow", body, reports):
            return 1
        if args.first_boundary:
            first = copy_input(source / "n52-fusion/FirstBoundary.lean")
            first_reports = ["OblongColumnFlow.no_earlier_start", "OblongColumnFlow.first_exchange"]
            if not check("FirstBoundary", first, first_reports):
                return 1
            concrete = copy_input(source / "n52-fusion/N52LeftBoundary.lean")
            if not check("N52LeftBoundary", concrete, ["W101N52.must_move_left"]):
                return 1
        return 0

    for module, filename in [
        ("OMAStatements/S_mo_314229", "statements/mo-314229.lean"),
        ("OMAReductions/R_mo_314229_R1", "reductions/mo-314229.R1.lean"),
        ("OMARegistered/PriorH1", "proofs/mo-314229.R1.H1.lean"),
    ]:
        if not check(module, copy_input(upstream / filename)):
            return 1

    seven = copy_input(source / "n48-28-196/SevenSquares28.lean")
    common, boundary, inventories = seven.partition("namespace Inventory5574")
    if not boundary:
        raise ValueError("Missing first inventory")
    shared = "\n".join(["import OMARegistered.PriorH1", copy_input(source / "certificate/Bridge.lean"),
                        copy_input(source / "n51-diagonal/TwoSquareShelf.lean"),
                        common, "end W101Side28", "#print axioms W101Side28.combine"])
    if not check("W101Tables", shared, ["W101Side28.combine"]):
        return 1
    seven_input = ("import W101Tables\nnamespace W101Side28\n"
                   "open OblongCertificate W101Shelf OMA.S_mo_314229\n" + boundary + inventories)
    macro_input = "import W101Tables\n" + copy_input(source / "n51-diagonal/Macro52Squares.lean")
    checks = []
    for name, body in [("Seven", seven_input), ("Macro52", macro_input)]:
        names = re.findall(r"^#print axioms (\S+)$", body, flags=re.MULTILINE)
        if len(names) != (15 if name == "Seven" else 5):
            raise ValueError("Unexpected number of checked declarations in " + name)
        checks.append(check(name, body, names))
    return 0 if all(checks) else 1


if __name__ == "__main__":
    sys.exit(main())
