"""Compile and independently kernel-replay four exact Core Sun research modules."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import traceback

SESSION = "sess-20261210-0037-a639"
SOURCES = (
    ("lemmas/SunDigitPeelingA639.lean", "lemmas.SunDigitPeelingA639"),
    ("lemmas/SunDigitPeelingCompositionA639.lean", "lemmas.SunDigitPeelingCompositionA639"),
    ("lemmas/SunCoreCapacityA639.lean", "lemmas.SunCoreCapacityA639"),
    ("lemmas/SunPeelingCertificateA639.lean", "lemmas.SunPeelingCertificateA639"),
)
AUDIT_NAMES_BY_MODULE = {
    "lemmas.SunDigitPeelingA639": (
        "SunDigitPeelingA639.mem_surviving",
        "SunDigitPeelingA639.countP_le_one_of_unique",
        "SunDigitPeelingA639.blocked_count_le",
        "SunDigitPeelingA639.surviving_length_lower",
        "SunDigitPeelingA639.surviving_nodup",
        "SunDigitPeelingA639.digit_survivors_bound",
        "SunDigitPeelingA639.digit_survivor_exists",
        "SunDigitPeelingA639.extensions_count",
        "SunDigitPeelingA639.extensions_nodup",
    ),
    "lemmas.SunDigitPeelingCompositionA639": (
        "SunDigitPeelingCompositionA639.blocked_count_le_sum",
        "SunDigitPeelingCompositionA639.surviving_length_lower_sum",
        "SunDigitPeelingCompositionA639.survivor_exists_of_sum_lt",
        "SunDigitPeelingCompositionA639.advance_count",
        "SunDigitPeelingCompositionA639.advance_nodup",
        "SunDigitPeelingCompositionA639.mem_advance",
        "SunDigitPeelingCompositionA639.complete_count",
        "SunDigitPeelingCompositionA639.complete_nodup",
        "SunDigitPeelingCompositionA639.mem_complete",
    ),
    "lemmas.SunCoreCapacityA639": (
        "SunCoreCapacityA639.coordinate_ratio",
        "SunCoreCapacityA639.product_mono",
        "SunCoreCapacityA639.product_positive",
        "SunCoreCapacityA639.product_ratio",
        "SunCoreCapacityA639.grid_length",
        "SunCoreCapacityA639.grid_vector_length",
        "SunCoreCapacityA639.grid_nodup",
        "SunCoreCapacityA639.rectangle_count",
        "SunCoreCapacityA639.rectangle_ratio",
        "SunCoreCapacityA639.scaled_sum_bound",
        "SunCoreCapacityA639.normalized_survivor_exists",
        "SunCoreCapacityA639.normalized_survivor_count",
        "SunCoreCapacityA639.cartesian_survivor_count",
        "SunCoreCapacityA639.cartesian_survivor_exists",
    ),
    "lemmas.SunPeelingCertificateA639": (
        "SunPeelingCertificateA639.checkSegment_append",
        "SunPeelingCertificateA639.peeling_verified",
        "SunPeelingCertificateA639.table_sizes",
        "SunPeelingCertificateA639.digit_budgets",
        "SunPeelingCertificateA639.every_digit_has_spare",
        "SunPeelingCertificateA639.exact_charge_total",
        "SunPeelingCertificateA639.exact_period",
        "SunPeelingCertificateA639.core_period",
        "SunPeelingCertificateA639.all_table_moduli_divide",
        "SunPeelingCertificateA639.core_moduli_divide",
        "SunPeelingCertificateA639.exact_axis_lower_bounds",
        "SunPeelingCertificateA639.core_budget_identity",
        "SunPeelingCertificateA639.core_budget_strict",
        "SunPeelingCertificateA639.exact_restoration_factor",
        "SunPeelingCertificateA639.positive_bound",
    ),
}
EXPECTED_AUDIT_NAMES = tuple(
    name for _, module in SOURCES for name in AUDIT_NAMES_BY_MODULE[module]
)
ALLOWED_LOCAL_IMPORTS = {
    "lemmas.SunDigitPeelingA639": set(),
    "lemmas.SunDigitPeelingCompositionA639": {"lemmas.SunDigitPeelingA639"},
    "lemmas.SunCoreCapacityA639": {"lemmas.SunDigitPeelingA639", "lemmas.SunDigitPeelingCompositionA639"},
    "lemmas.SunPeelingCertificateA639": {"lemmas.SunDigitPeelingA639", "lemmas.SunDigitPeelingCompositionA639", "lemmas.SunCoreCapacityA639"},
}
LEAN_RELEASE_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_RELEASES = {
    "linux": {
        "asset": "lean-4.33.1-linux.tar.zst",
        "sha256": "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
        "exe_suffix": "",
    },
    "win32": {
        "asset": "lean-4.33.1-windows.zip",
        "sha256": "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d",
        "exe_suffix": ".exe",
    },
}
HARNESS_PATH = "verification/pointwise-representability/session-a639/runner_windows.py"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-DwarningAsError=true", "-DElab.async=false",
         "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096"]
UTC = datetime.timezone.utc

def sha256(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def code_without_comments_or_strings(text):
    """Keep token boundaries while removing Lean nested comments and strings."""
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
        raise ValueError("Unterminated source comment")
    return "".join(out)

def source_imports(code):
    """Read all import tokens, including multiple modules on one source line."""
    imports = []
    for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", code):
        words = match[1].split()
        if words and words[0] == "all":
            words = words[1:]
        if not words:
            raise ValueError("Empty import declaration")
        for imported in words:
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", imported):
                raise ValueError("Unsupported import syntax: " + imported)
            imports.append(imported)
    return imports

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", required=True, type=Path)
    parser.add_argument("--checkout", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    parser.add_argument("--audit-names", default=os.environ.get("SUN_AUDIT_NAMES", ""))
    args = parser.parse_args()
    checkout, results = args.checkout.resolve(), args.results.resolve()
    lean_root = args.lean_root.resolve()
    results.mkdir(parents=True, exist_ok=True)
    project = results / "project"
    project.mkdir()
    names = args.audit_names.split() if args.audit_names else list(EXPECTED_AUDIT_NAMES)
    if not names or len(names) != len(set(names)):
        raise ValueError("Supply a nonempty unique list of exact public theorem names")
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+", n) for n in names):
        raise ValueError("Audit names must be fully qualified plain Lean identifiers")
    if set(names) != set(EXPECTED_AUDIT_NAMES):
        raise ValueError("Audit list must cover every expected public theorem: missing="
                         + str(sorted(set(EXPECTED_AUDIT_NAMES) - set(names)))
                         + ", unexpected=" + str(sorted(set(names) - set(EXPECTED_AUDIT_NAMES))))
    names = list(EXPECTED_AUDIT_NAMES)
    release = LEAN_RELEASES.get(sys.platform)
    if release is None:
        raise ValueError("Unsupported platform for the pinned release: " + sys.platform)
    suffix = release["exe_suffix"]
    lean = lean_root / "bin" / ("lean" + suffix)
    leanchecker = lean_root / "bin" / ("leanchecker" + suffix)
    environment = dict(os.environ, LEAN_PATH=str(project), LEAN_NUM_THREADS="2")
    environment["PATH"] = str(lean_root / "bin") + os.pathsep + environment.get("PATH", "")
    environment.pop("LEAN_SYSROOT", None)
    receipt = {
        "kind": "core_research_module_kernel_replay",
        "session": SESSION,
        "started_utc": datetime.datetime.now(UTC).isoformat(),
        "state": "incomplete",
        "official_checker_run": False,
        "registered_problem_solved": False,
        "replay_scope": "Each full module and all of its imported constants are replayed "
                        "in a fresh environment by the official Lean leanchecker executable.",
        "external_verifier": False,
        "harness_sha256": sha256(Path(__file__).read_bytes()),
        "run_url": "https://github.com/" + os.environ.get("GITHUB_REPOSITORY", "")
                   + "/actions/runs/" + os.environ.get("GITHUB_RUN_ID", ""),
        "audit_names": names, "expected_public_theorem_count": len(EXPECTED_AUDIT_NAMES),
        "source_order": [module for _, module in SOURCES],
        "allowed_local_imports": {module: sorted(allowed)
                                  for module, allowed in ALLOWED_LOCAL_IMPORTS.items()},
        "commands": [], "sources": [], "named_axioms": {},
    }

    def checkpoint():
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(argv, cwd, label, timeout=900):
        command = [str(x) for x in argv]
        started = time.monotonic()
        try:
            proc = subprocess.run(command, cwd=cwd, env=environment,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
            rc, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as error:
            rc, out, err = 124, error.stdout or b"", error.stderr or b""
        (results / (label + ".stdout")).write_bytes(out)
        (results / (label + ".stderr")).write_bytes(err)
        receipt["commands"].append({
            "command": command, "cwd": str(cwd), "exit_code": rc,
            "seconds": round(time.monotonic() - started, 3),
            "stdout": label + ".stdout", "stderr": label + ".stderr",
            "stdout_sha256": sha256(out), "stderr_sha256": sha256(err),
        })
        checkpoint()
        print(label, "exit", rc, flush=True)
        if rc:
            raise RuntimeError(label + " failed with exit " + str(rc))
        return out

    try:
        commit = run(["git", "rev-parse", "HEAD"], checkout, "source-commit").decode().strip()
        if os.environ.get("GITHUB_SHA") and commit != os.environ["GITHUB_SHA"]:
            raise ValueError("Checkout is not the workflow's exact source commit")
        receipt["source_commit"] = commit
        committed_harness = run(["git", "show", commit + ":" + HARNESS_PATH], checkout,
                                "committed-harness")
        if committed_harness != Path(__file__).read_bytes():
            raise ValueError("Runner bytes differ from the committed harness")
        receipt["harness_git_blob"] = git_blob(committed_harness)
        receipt["source_tree"] = run(["git", "rev-parse", "HEAD^{tree}"], checkout,
                                     "source-tree").decode().strip()
        receipt["lean_version"] = run([lean, "--version"], project, "lean-version").decode().strip()
        if ("version 4.33.1," not in receipt["lean_version"]
                or LEAN_RELEASE_COMMIT not in receipt["lean_version"]):
            raise ValueError("This verification requires the exact Lean 4.33.1 release commit")
        receipt["lean_binary_sha256"] = sha256(lean.read_bytes())
        receipt["leanchecker_binary_sha256"] = sha256(leanchecker.read_bytes())
        receipt["runtime_platform"] = sys.platform
        receipt["lean_release_asset"] = release["asset"]
        receipt["lean_release_sha256"] = release["sha256"]
        receipt["compiler_flags"] = FLAGS
        receipt["lean_path"] = str(project)
        for number, (path, module) in enumerate(SOURCES, 1):
            raw = (checkout / path).read_bytes()
            pinned = run(["git", "show", commit + ":" + path], checkout,
                         "committed-source-" + str(number))
            if pinned != raw:
                raise ValueError("Working source differs from committed source: " + path)
            code = code_without_comments_or_strings(raw.decode())
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b|#\s*(eval|exec)", code):
                raise ValueError("Source contains a prohibited proof bypass: " + path)
            imports = source_imports(code)
            for imported in imports:
                if imported in {"Init", "Std", "Lean"} or imported.startswith(("Init.", "Std.", "Lean.")):
                    continue
                if imported not in ALLOWED_LOCAL_IMPORTS[module]:
                    raise ValueError("Import is not an allowed earlier local module: "
                                     + module + " imports " + imported)
            namespace = module.removeprefix("lemmas.")
            declared_names = [
                namespace + "." + name
                for name in re.findall(
                    r"(?m)^\s*(?:(?:public|protected)\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b",
                    code)
            ]
            if (len(declared_names) != len(set(declared_names))
                    or set(declared_names) != set(AUDIT_NAMES_BY_MODULE[module])):
                raise ValueError("Public theorem manifest differs from source: " + module
                                 + ", declared=" + str(declared_names))
            destination = project / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(raw)
            binding = {"path": path, "module": module, "git_blob": git_blob(raw),
                       "sha256": sha256(raw), "bytes": len(raw), "imports": imports,
                       "public_theorems": declared_names}
            receipt["sources"].append(binding)
            olean = destination.with_suffix(".olean")
            run([lean, *FLAGS, "--json", "-o", olean, path], project,
                "compile-" + str(number))
            binding["olean_sha256"] = sha256(olean.read_bytes())
            checkpoint()
        audit_lines = ["prelude"] + ["import " + module for _, module in SOURCES] + [""]
        expected = {}
        for name in names:
            audit_lines.append("#check @_root_." + name)
            type_line = len(audit_lines)
            audit_lines.append("#print axioms _root_." + name)
            expected[len(audit_lines)] = (name, type_line)
        audit_file = project / "SunA639AxiomAudit.lean"
        audit_file.write_text("\n".join(audit_lines) + "\n")
        audit_raw = run([lean, *FLAGS, "--json", audit_file.name], project, "named-axiom-audit")
        messages = [json.loads(line) for line in audit_raw.decode().splitlines() if line.strip()]
        infos = {}
        for message in messages:
            if (message.get("severity") == "information"
                    and Path(message.get("fileName", "")).name == audit_file.name):
                infos.setdefault(message.get("pos", {}).get("line"), []).append(message["data"])
        for line, (name, type_line) in expected.items():
            type_reports = infos.get(type_line, [])
            if len(type_reports) != 1:
                raise ValueError("Missing or duplicate exact theorem type report: " + name)
            reports = infos.get(line, [])
            if len(reports) != 1:
                raise ValueError("Missing or duplicate kernel axiom report: " + name)
            report = reports[0].strip()
            if report == "'" + name + "' does not depend on any axioms":
                axioms = set()
            else:
                match = re.fullmatch(re.escape("'" + name + "'")
                                     + r" depends on axioms: \[([^\]]*)\]", report)
                if not match:
                    raise ValueError("Unexpected axiom report: " + report)
                axioms = {x.strip() for x in match[1].split(",") if x.strip()}
            if not axioms <= ALLOWED_AXIOMS:
                raise ValueError("Unapproved axioms for " + name + ": " + str(sorted(axioms)))
            receipt["named_axioms"][name] = {"axioms": sorted(axioms), "report": report,
                                            "type_messages": type_reports}
        for number, binding in enumerate(receipt["sources"], 1):
            raw = run([leanchecker, "--fresh", "--verbose", binding["module"]],
                      project, "fresh-kernel-replay-" + str(number))
            expected_marker = "replaying " + binding["module"] + " with --fresh"
            if expected_marker not in raw.decode():
                raise ValueError("Fresh replay did not identify the exact module")
            if sha256((project / binding["path"]).read_bytes()) != binding["sha256"]:
                raise ValueError("Source bytes changed during verification")
            if sha256((project / binding["path"]).with_suffix(".olean").read_bytes()) != binding["olean_sha256"]:
                raise ValueError("Compiled object changed during replay")
            binding["fresh_kernel_replay"] = "passed"
            checkpoint()
        receipt["compiled_objects"] = {
            path.relative_to(project).as_posix(): sha256(path.read_bytes())
            for path in sorted(project.rglob("*"))
            if path.is_file() and (".olean" in path.name or path.suffix == ".ilean")
        }
        receipt["state"] = "accepted"
    except Exception as error:
        receipt["state"] = "failed"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (results / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        receipt["finished_utc"] = datetime.datetime.now(UTC).isoformat()
        checkpoint()

if __name__ == "__main__":
    main()

