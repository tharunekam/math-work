"""Exercise the W863 verifier with process-result fixtures and real .olean file presence checks."""

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import platform
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch


GRAPH = {
    "W863Root": [],
    "W863Independent": [],
    "W863Child": ["W863Root"],
    "W863Grand": ["W863Child"],
    "W863Mixed": ["W863Child", "W863Independent"],
}
CASES = (
    "clean", "compile_warning_stdout", "compile_warning_stderr",
    "compile_warning_split_streams", "compile_failure_with_object",
    "missing_object_after_success", "audit_warning_stdout", "audit_warning_stderr",
    "audit_warning_split_streams", "audit_failure", "missing_report",
    "unexpected_report", "forbidden_axiom", "duplicate_report", "no_reports",
)
WARNING_TEXT = "warning: fixture diagnostic"
TAGGED_WARNING = "warning(lean.fixture): fixture diagnostic"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob_id(path):
    data = path.read_bytes()
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def declarations(module):
    return [f"{module}.trimmed", f"{module}.plain"]


def fixture_run(case, invocations):
    def run(command):
        output = {"command": command, "exit_code": 0, "stdout": "", "stderr": ""}
        if command == ["lean", "--version"]:
            output["stdout"] = "Lean process-result fixture\n"
            return output
        if command[:3] != ["lake", "env", "lean"]:
            raise AssertionError(f"Unexpected external command {command!r}")
        if "-o" in command:
            target = Path(command[command.index("-o") + 1])
            module = Path(command[-1]).stem
            if module in GRAPH:
                if target.exists():
                    raise AssertionError(f"Stale module output was present at compile time: {target}")
                invocations.append(("compile", module))
            if module != "W863Root" or case != "missing_object_after_success":
                target.write_bytes(b"fixture object\n")
            if module == "W863Root":
                if case == "compile_failure_with_object":
                    output.update(exit_code=7, stderr="fixture compile failure\n")
                elif case == "compile_warning_stdout":
                    output["stdout"] = "Fixture.lean:5:2: " + WARNING_TEXT + "\n"
                elif case == "compile_warning_stderr":
                    output["stderr"] = TAGGED_WARNING + "\n"
                elif case == "compile_warning_split_streams":
                    output.update(stdout="progress", stderr=WARNING_TEXT + "\n")
            return output
        if command[-1] != "W863Audit.lean":
            raise AssertionError(f"Unexpected Lean command {command!r}")
        source = Path(command[-1]).read_text(encoding="utf-8").splitlines()
        module = source[0].removeprefix("import ")
        if source[1:] != [f"#print axioms {d}" for d in declarations(module)]:
            raise AssertionError(f"Unexpected audit input {source!r}")
        invocations.append(("audit", module))
        first, second = declarations(module)
        allowed = f"'{first}' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
        clean = f"'{second}' does not depend on any axioms"
        forbidden = f"'{first}' depends on axioms: [Fixture.badAxiom]"
        reports = [allowed, clean]
        if module == "W863Root":
            if case == "missing_report":
                reports = [allowed]
            elif case == "unexpected_report":
                reports.append("'Fixture.extra' does not depend on any axioms")
            elif case == "forbidden_axiom":
                reports = [forbidden, clean]
            elif case == "duplicate_report":
                reports = [forbidden, allowed, clean]
            elif case == "no_reports":
                reports = []
            elif case == "audit_warning_stdout":
                reports.append(TAGGED_WARNING)
            elif case == "audit_warning_stderr":
                output["stderr"] = WARNING_TEXT + "\n"
            elif case == "audit_failure":
                output.update(exit_code=3, stderr="fixture audit failure\n")
        output["stdout"] = "\n".join(reports) + "\n"
        if module == "W863Root" and case == "audit_warning_split_streams":
            output["stdout"] += "progress"
            output["stderr"] = WARNING_TEXT + "\n"
        return output
    return run


def one_case(checker, upstream, name):
    with tempfile.TemporaryDirectory(prefix="w863-check-") as directory:
        work = Path(directory)
        source = work / "source"
        source.mkdir()
        manifest = {module: declarations(module) for module in GRAPH}
        (source / "modules.json").write_text(json.dumps(manifest), encoding="utf-8")
        objects = work / ".lake/build/lib/lean"
        objects.mkdir(parents=True)
        for module, deps in GRAPH.items():
            imports = "".join(f"import {dep}\n" for dep in deps)
            (source / f"{module}.lean").write_text(
                imports + f"namespace {module}\ntheorem plain : True := trivial\n"
                + f"theorem trimmed : True := trivial\nend {module}\n", encoding="utf-8")
            (objects / f"{module}.olean").write_bytes(b"stale preexisting object\n")
        output = work / "receipts"
        args = ["check_helpers.py", str(source), str(upstream / "statements/wp-hodge-conjecture.lean"),
                str(output), "fixture"]
        invocations = []
        stream = io.StringIO()
        with (contextlib.chdir(work), patch.object(sys, "argv", args),
              patch.dict(os.environ, {"UPSTREAM": "fixture", "FORMAL": "fixture", "MATHLIB": "fixture"}),
              patch.object(checker, "run", fixture_run(name, invocations)),
              contextlib.redirect_stdout(stream)):
            result = checker.verify()
        receipt = json.loads((output / "receipt.json").read_text(encoding="utf-8"))
        partial = json.loads((output / "partial-receipt.json").read_text(encoding="utf-8"))
        lines = stream.getvalue().splitlines()
        emitted = [json.loads(line.removeprefix("W863_MODULE ")) for line in lines if line.startswith("W863_MODULE ")]
        terminal = [json.loads(line.removeprefix("W863_RECEIPT ")) for line in lines if line.startswith("W863_RECEIPT ")]
        rows = receipt["modules"]
        checks = []

        def check(condition, diagnostic):
            if not condition:
                checks.append(diagnostic)

        good = name == "clean"
        no_object = name in ("compile_failure_with_object", "missing_object_after_success")
        compile_warning = name.startswith("compile_warning")
        check(result is good and receipt.get("passed") is good, "full verdict")
        check(list(rows) == list(GRAPH), "full manifest coverage")
        check([row["module"] for row in emitted] == list(GRAPH), "per-module log coverage")
        check(terminal == [receipt], "terminal log/file identity")
        check(partial["modules"] == rows, "partial/final module identity")
        for module, deps in GRAPH.items():
            row = rows[module]
            expected_pass = good or module == "W863Independent"
            blocked = no_object and module not in ("W863Root", "W863Independent")
            ready = not blocked and not (no_object and module == "W863Root")
            audit = ready and not (compile_warning and module == "W863Root")
            check(row["passed"] is expected_pass, f"{module} strict verdict")
            check(row["object_ready"] is ready, f"{module} diagnostic object")
            check((("compile", module) in invocations) is (not blocked), f"{module} compile invocation")
            check((("audit", module) in invocations) is audit, f"{module} audit invocation")
            if blocked:
                check(row.get("blocked_by") == [d for d in deps if not rows[d]["object_ready"]], f"{module} blockers")
            elif deps:
                expected = [] if good else [d for d in deps if d != "W863Independent"]
                check(row.get("unverified_imports", []) == expected, f"{module} inherited failed audit")
        if name == "duplicate_report":
            check(rows["W863Root"].get("duplicate_reports") == ["W863Root.trimmed"], "duplicate report recorded")
        return {
            "case": name,
            "expected_verifier_exit": int(not good),
            "observed_verifier_exit": int(not result),
            "objects": [m for m in GRAPH if rows[m]["object_ready"]],
            "audited": [m for kind, m in invocations if kind == "audit"],
            "passed": [m for m in GRAPH if rows[m]["passed"]],
            "mismatches": checks,
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("upstream", type=Path, help="Upstream tree containing the frozen statement and R1 reduction")
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    checker_path = args.checker.resolve()
    upstream = args.upstream.resolve()
    spec = importlib.util.spec_from_file_location("w863_frozen_checker", checker_path)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    inputs = {
        "statement": sha256(upstream / "statements/wp-hodge-conjecture.lean"),
        "R1": sha256(upstream / "reductions/wp-hodge-conjecture.R1.lean"),
    }
    cases = [one_case(checker, upstream, case) for case in CASES]
    failures = [r["case"] for r in cases if r["mismatches"]]
    receipt = {
        "scope": "Native CPython verifier execution with controlled Lean process results and actual filesystem operations",
        "checker_blob": blob_id(checker_path), "fixture_blob": blob_id(Path(__file__)),
        "inputs_sha256": inputs, "python": platform.python_version(), "platform": platform.platform(),
        "cases": cases, "failed_cases": failures, "passed": not failures,
    }
    args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"cases": len(cases), "passed_cases": len(cases) - len(failures),
                      "failed_cases": failures, "checker_blob": receipt["checker_blob"]}, sort_keys=True))
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
