"""Verify each owned Sun prime/order module, preserving independent partial receipts."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import traceback

SESSION = "sess-20261210-0106-062e"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RUNNER = "verification/pointwise-representability/session-062e/check.py"
WORKFLOW = ".github/workflows/sun-prime-order-062e.yml"
MODULES = [
    ("lemmas.SunPrimeOrder062e", [
        "SunPrimeOrder062e.mul_pow_eq_mul_pow_iff_mod",
        "SunPrimeOrder062e.mul_pow_eq_iff_residue",
        "SunPrimeOrder062e.mul_pow_eq_empty_or_unique_residue",
        "SunPrimeOrder062e.natCast_isUnit_of_prime_not_dvd",
        "SunPrimeOrder062e.orderOf_pos_of_prime_not_dvd",
        "SunPrimeOrder062e.prime_badExponent_iff_residue",
        "SunPrimeOrder062e.prime_badExponent_empty_or_unique_residue",
    ]),
    ("lemmas.SunPrimeOrderData062e", [
        "SunPrimeOrderData062e.rows_sound",
        "SunPrimeOrderData062e.rows_length",
        "SunPrimeOrderData062e.rows_complete",
        "SunPrimeOrderData062e.prime_order_table",
    ]),
    ("lemmas.SunPrimeOrderBridge062e", [
        "SunPrimeOrderBridge062e.row_not_dvd_nine",
        "SunPrimeOrderBridge062e.row_not_dvd_coefficient",
        "SunPrimeOrderBridge062e.row_order_positive",
        "SunPrimeOrderBridge062e.row_bad_empty_or_unique_residue",
        "SunPrimeOrderBridge062e.exists_forbidden_family",
        "SunPrimeOrderBridge062e.exists_total_forbidden_family",
        "SunPrimeOrderBridge062e.exists_total_safe_family",
    ]),
    ("lemmas.SunPrimeOrderApplication062e", [
        "SunPrimeOrderApplication062e.dvd_residual_iff_bad",
        "SunPrimeOrderApplication062e.unshift_class",
        "SunPrimeOrderApplication062e.exists_residual_sieve",
        "SunPrimeOrderApplication062e.counted_positive_residuals",
    ]),
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-DwarningAsError=true", "-DElab.async=false",
         "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096"]


def sha(path):
    result = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for block in iter(lambda: handle.read(1048576), b""):
            result.update(block)
    return result.hexdigest()


def strip_comments_strings(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            out.append(" ")
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unterminated Lean comment")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("lean-root", "checkout", "mathlib", "formal-pin", "results"):
        parser.add_argument("--" + option, required=True, type=Path)
    args = parser.parse_args()
    checkout, mathlib, formal = args.checkout.resolve(), args.mathlib.resolve(), args.formal_pin.resolve()
    leanroot, result = args.lean_root.resolve(), args.results.resolve()
    result.mkdir(parents=True, exist_ok=True)
    project = result / "project"
    project.mkdir()
    lean, lake, checker = [leanroot / "bin" / name for name in ("lean", "lake", "leanchecker")]
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["PATH"] = str(leanroot / "bin") + os.pathsep + env["PATH"]
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)
    now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt = {
        "session": SESSION, "state": "incomplete", "started_utc": now(),
        "kind": "pinned_mathlib_support_module_check",
        "official_checker_run": False, "registered_problem_solved": False,
        "external_verifier": False,
        "scope": "Prime/order support only; not a proof of registered H2 or the parent conjecture.",
        "formal_conjectures_commit": FC, "mathlib_commit": MATHLIB,
        "lean_archive_sha256": ARCHIVE_SHA256, "harness_sha256": sha(__file__),
        "run_url": "https://github.com/" + env.get("GITHUB_REPOSITORY", "")
                   + "/actions/runs/" + env.get("GITHUB_RUN_ID", ""),
        "run_attempt": env.get("GITHUB_RUN_ATTEMPT", ""),
        "compiler_flags": FLAGS, "commands": [], "sources": [], "named_axioms": {},
        "audit_names": [name for _, names in MODULES for name in names],
    }
    active = None

    def save():
        (result / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(argv, cwd, label, timeout=180):
        command = [str(item) for item in argv]
        start = time.monotonic()
        stdout, stderr = result / (label + ".stdout"), result / (label + ".stderr")
        with stdout.open("wb") as out, stderr.open("wb") as err:
            try:
                proc = subprocess.run(command, cwd=cwd, env=env, stdout=out, stderr=err, timeout=timeout)
                rc = proc.returncode
            except subprocess.TimeoutExpired:
                rc = 124
        receipt["commands"].append({
            "command": command, "cwd": str(cwd), "exit_code": rc,
            "seconds": round(time.monotonic() - start, 3),
            "stdout": stdout.name, "stderr": stderr.name,
            "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr),
        })
        (result / (label + ".exit.txt")).write_text(str(rc) + "\n")
        save()
        print(label, "exit", rc, flush=True)
        if rc:
            print(stdout.read_text(errors="replace")[-12000:], flush=True)
            print(stderr.read_text(errors="replace")[-12000:], flush=True)
            raise RuntimeError(label + " failed with exit " + str(rc))
        return stdout.read_bytes()

    try:
        names = receipt["audit_names"]
        assert names and len(names) == len(set(names))
        assert all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+", n) for n in names)
        commit = run(["git", "rev-parse", "HEAD"], checkout, "source-commit").decode().strip()
        if commit != env.get("GITHUB_SHA"):
            raise ValueError("Source checkout is not the workflow's exact head")
        receipt["source_commit"] = commit
        receipt["source_tree"] = run(["git", "rev-parse", "HEAD^{tree}"], checkout, "source-tree").decode().strip()
        receipt["harness_files"] = {}
        for index, path in enumerate((RUNNER, WORKFLOW), 1):
            if run(["git", "show", commit + ":" + path], checkout, "committed-harness-" + str(index)) != (checkout / path).read_bytes():
                raise ValueError("Uncommitted verifier bytes: " + path)
            receipt["harness_files"][path] = sha(checkout / path)
        if (checkout / RUNNER).read_bytes() != Path(__file__).read_bytes():
            raise ValueError("Executing runner differs from its committed bytes")
        for label, folder, expected in (("mathlib", mathlib, MATHLIB), ("formal", formal, FC)):
            actual = run(["git", "rev-parse", "HEAD"], folder, label + "-commit").decode().strip()
            if actual != expected:
                raise ValueError(label + " checkout is not pinned")
            run(["git", "diff", "--exit-code", "HEAD", "--", "lean-toolchain", "lake-manifest.json"],
                folder, label + "-manifest-clean")
            if (folder / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
                raise ValueError("Wrong toolchain in " + label)
        manifest = json.loads((formal / "lake-manifest.json").read_text())
        dependencies = [p for p in manifest["packages"] if p["name"] == "mathlib"]
        if len(dependencies) != 1 or dependencies[0]["rev"] != MATHLIB:
            raise ValueError("Formal-conjectures dependency pin does not match Mathlib")
        receipt["formal_manifest_sha256"] = sha(formal / "lake-manifest.json")
        receipt["mathlib_manifest_sha256"] = sha(mathlib / "lake-manifest.json")
        version = run([lean, "--version"], project, "lean-version").decode().strip()
        if "version 4.33.1" not in version or LEAN_COMMIT[:12] not in version:
            raise ValueError("Wrong Lean version/compiler commit: " + version)
        receipt["lean_version"] = version
        receipt["lean_binary_sha256"], receipt["leanchecker_binary_sha256"] = sha(lean), sha(checker)
        leanpath = run([lake, "env", "printenv", "LEAN_PATH"], mathlib, "mathlib-lean-path").decode().strip()
        paths = [str((mathlib / p).resolve()) for p in leanpath.split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(project), *paths])
        receipt["lean_path"] = env["LEAN_PATH"]
        owned = {module for module, _ in MODULES}

        # Finish and record each module before attempting the next module.
        for number, (module, audit_names) in enumerate(MODULES, 1):
            path = module.replace(".", "/") + ".lean"
            raw = (checkout / path).read_bytes()
            active = {"module": module, "path": path, "state": "incomplete",
                      "audit_names": audit_names, "named_axioms": {}}
            receipt["sources"].append(active)
            if run(["git", "show", commit + ":" + path], checkout, "committed-source-" + str(number)) != raw:
                raise ValueError("Working source differs from the commit: " + path)
            code = strip_comments_strings(raw.decode())
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b|#\s*(eval|exec)", code):
                raise ValueError("Prohibited proof bypass in " + path)
            for imported in re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\s]+)", code):
                if not (imported in {"Init", "Std", "Lean"} | owned
                        or imported.startswith(("Init.", "Std.", "Lean.", "Mathlib."))):
                    raise ValueError("Unexpected external import: " + imported)
            destination = project / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(raw)
            active["sha256"], active["bytes"] = sha(destination), len(raw)
            obj = destination.with_suffix(".olean")
            run([lean, *FLAGS, "--json", "-o", obj, path], project, "compile-" + str(number), timeout=(720 if number == 2 else 360))
            active["compile_exit_code"], active["olean_sha256"] = 0, sha(obj)
            save()

            lines, expected = ["import " + module, ""], {}
            for name in audit_names:
                lines.append("#check @_root_." + name)
                type_line = len(lines)
                lines.append("#print axioms _root_." + name)
                expected[len(lines)] = (name, type_line)
            audit_file = project / ("Sun062eAudit" + str(number) + ".lean")
            audit_file.write_text("\n".join(lines) + "\n")
            output = run([lean, *FLAGS, "--json", audit_file.name], project,
                         "axioms-" + str(number), timeout=120)
            infos = {}
            for line in output.decode().splitlines():
                if not line.strip():
                    continue
                message = json.loads(line)
                if (message.get("severity") == "information"
                        and Path(message.get("fileName", "")).name == audit_file.name):
                    infos.setdefault(message.get("pos", {}).get("line"), []).append(message["data"])
            for line, (name, type_line) in expected.items():
                reports = infos.get(line, [])
                if len(reports) != 1 or len(infos.get(type_line, [])) != 1:
                    raise ValueError("Missing/duplicate axiom or type report for " + name)
                report = reports[0].strip()
                if report == "'" + name + "' does not depend on any axioms":
                    axioms = set()
                else:
                    match = re.fullmatch(re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]", report)
                    if not match:
                        raise ValueError("Unexpected axiom report: " + report)
                    axioms = {item.strip() for item in match[1].split(",") if item.strip()}
                if not axioms <= ALLOWED:
                    raise ValueError("Unapproved axioms for " + name + ": " + str(sorted(axioms)))
                data = {"axioms": sorted(axioms), "report": report, "type_messages": infos[type_line]}
                active["named_axioms"][name] = data
                receipt["named_axioms"][name] = data
            save()
            output = run([checker, "--fresh", "--verbose", module], project,
                         "fresh-kernel-" + str(number), timeout=720)
            if ("replaying " + module + " with --fresh") not in output.decode(errors="replace"):
                raise ValueError("Native fresh replay did not identify the exact module")
            if sha(destination) != active["sha256"] or sha(obj) != active["olean_sha256"]:
                raise ValueError("Source or compiled object changed during verification")
            active["fresh_kernel_replay"], active["kernel_exit_code"], active["state"] = "passed", 0, "accepted"
            save()
            print(module, "accepted", flush=True)
        receipt["state"], receipt["exit_code"] = "accepted", 0
        (result / "exit.txt").write_text("0\n")
    except Exception as error:
        if active is not None and active["state"] != "accepted":
            active["state"] = "failed"
        receipt["state"], receipt["exit_code"] = "failed", 1
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (result / "failure.txt").write_text(traceback.format_exc())
        (result / "exit.txt").write_text("1\n")
        raise
    finally:
        receipt["finished_utc"] = now()
        save()


if __name__ == "__main__":
    main()
