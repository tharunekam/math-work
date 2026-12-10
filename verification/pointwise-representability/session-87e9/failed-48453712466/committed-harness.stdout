"""Verify the exact five-module reverse-peeling closure with full fresh kernel replay.

Adapted from a639 runner blob 5f7f78b1a376445d10c4678bf241b831f91e4910.
Original sieve: sess-20261208-1450-91c7b2. Dependency APIs: sess-20261210-0037-a639.
Owned schedule/adapter and this verification adaptation: sess-20261210-010820-87e9.
This is conditional research support, not acceptance of the registered conjecture.
"""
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

SESSION = "sess-20261210-010820-87e9"
SOURCE_BINDINGS = json.loads(r'''[
  {
    "path": "lemmas/SunDigitPeelingA639.lean",
    "module": "lemmas.SunDigitPeelingA639",
    "git_blob": "925148f7370baccb6462eda6c03a0ba145653bdd",
    "sha256": "e9b77e57a6546612e72a126b33c51908e2dc4c206b9edc635c321ea5c15aac53",
    "bytes": 9931,
    "public_theorems": [
      "SunDigitPeelingA639.mem_surviving",
      "SunDigitPeelingA639.countP_le_one_of_unique",
      "SunDigitPeelingA639.blocked_count_le",
      "SunDigitPeelingA639.surviving_length_lower",
      "SunDigitPeelingA639.surviving_nodup",
      "SunDigitPeelingA639.digit_survivors_bound",
      "SunDigitPeelingA639.digit_survivor_exists",
      "SunDigitPeelingA639.extensions_count",
      "SunDigitPeelingA639.extensions_nodup"
    ],
    "strict": false
  },
  {
    "path": "lemmas/SunDigitPeelingCompositionA639.lean",
    "module": "lemmas.SunDigitPeelingCompositionA639",
    "git_blob": "2a8d5644bc89394222f6fc45bf3abfc38eca7f77",
    "sha256": "23ce629ddb6cb91ead081c5ec20b9d5c58a7e2a5162fb087f7e83ade43be4c73",
    "bytes": 10797,
    "public_theorems": [
      "SunDigitPeelingCompositionA639.blocked_count_le_sum",
      "SunDigitPeelingCompositionA639.surviving_length_lower_sum",
      "SunDigitPeelingCompositionA639.survivor_exists_of_sum_lt",
      "SunDigitPeelingCompositionA639.advance_count",
      "SunDigitPeelingCompositionA639.advance_nodup",
      "SunDigitPeelingCompositionA639.mem_advance",
      "SunDigitPeelingCompositionA639.complete_count",
      "SunDigitPeelingCompositionA639.complete_nodup",
      "SunDigitPeelingCompositionA639.mem_complete"
    ],
    "strict": false
  },
  {
    "path": "lemmas/SunPeelingIteration87e9.lean",
    "module": "lemmas.SunPeelingIteration87e9",
    "git_blob": "da99df8737351012fa712fe91e5dd9c8e77e5d38",
    "sha256": "d16a8dcd52ab632d9d174c79695d6240dc78e285bc0e33b3e05ab3344a2cd28a",
    "bytes": 21660,
    "public_theorems": [
      "SunPeelingIteration87e9.positionBad_all_false",
      "SunPeelingIteration87e9.positionBad_unique",
      "SunPeelingIteration87e9.asStage_avoids",
      "SunPeelingIteration87e9.iterate_nil",
      "SunPeelingIteration87e9.iterate_cons",
      "SunPeelingIteration87e9.restorationFactor_nil",
      "SunPeelingIteration87e9.restorationFactor_cons",
      "SunPeelingIteration87e9.chargedRows_nil",
      "SunPeelingIteration87e9.chargedRows_cons",
      "SunPeelingIteration87e9.asStage_valid",
      "SunPeelingIteration87e9.mem_extend",
      "SunPeelingIteration87e9.extend_nodup",
      "SunPeelingIteration87e9.extend_count",
      "SunPeelingIteration87e9.iterate_nodup",
      "SunPeelingIteration87e9.iterate_count_of_uniqueAlong",
      "SunPeelingIteration87e9.uniqueAlong_of_uniform",
      "SunPeelingIteration87e9.iterate_count",
      "SunPeelingIteration87e9.iterate_append",
      "SunPeelingIteration87e9.restorationFactor_append",
      "SunPeelingIteration87e9.restorationFactor_reverse",
      "SunPeelingIteration87e9.chargedRows_append",
      "SunPeelingIteration87e9.mem_chargedRows_iff",
      "SunPeelingIteration87e9.countP_chargedRows_reverse",
      "SunPeelingIteration87e9.asStage_trace_iff",
      "SunPeelingIteration87e9.mem_iterate",
      "SunPeelingIteration87e9.trace_length",
      "SunPeelingIteration87e9.safeRows_append",
      "SunPeelingIteration87e9.iterate_preserves_constraints",
      "SunPeelingIteration87e9.restorationFactor_pos",
      "SunPeelingIteration87e9.iterate_has_member",
      "SunPeelingIteration87e9.iterate_preserves_constraints_of_compatibleAlong"
    ],
    "strict": true
  },
  {
    "path": "lemmas/SunPeelingCertificateA639.lean",
    "module": "lemmas.SunPeelingCertificateA639",
    "git_blob": "31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f",
    "sha256": "681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686",
    "bytes": 228664,
    "public_theorems": [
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
      "SunPeelingCertificateA639.positive_bound"
    ],
    "strict": false
  },
  {
    "path": "lemmas/SunPeelingSchedule87e9.lean",
    "module": "lemmas.SunPeelingSchedule87e9",
    "git_blob": "63044345309fc72e2baa016d9990a8a75eeafe13",
    "sha256": "d33f0c052aa67db6da8e4556fc500bec137914429a9af2889aa622dd26b02b36",
    "bytes": 20372,
    "public_theorems": [
      "SunPeelingSchedule87e9.charged_remaining_count",
      "SunPeelingSchedule87e9.mem_charged_or_remaining",
      "SunPeelingSchedule87e9.chargedSchedule_steps",
      "SunPeelingSchedule87e9.schedule_countP",
      "SunPeelingSchedule87e9.schedule_mem",
      "SunPeelingSchedule87e9.checkPeeling_head",
      "SunPeelingSchedule87e9.checkPeeling_finalRows",
      "SunPeelingSchedule87e9.checkPeeling_entry",
      "SunPeelingSchedule87e9.restorationStages_length",
      "SunPeelingSchedule87e9.restoration_charges_countP",
      "SunPeelingSchedule87e9.restoration_charges_mem",
      "SunPeelingSchedule87e9.accepted_countP",
      "SunPeelingSchedule87e9.accepted_coverage",
      "SunPeelingSchedule87e9.accepted_stage_budgets",
      "SunPeelingSchedule87e9.accepted_factor",
      "SunPeelingSchedule87e9.concrete_stage_count",
      "SunPeelingSchedule87e9.concrete_factor",
      "SunPeelingSchedule87e9.concrete_count_bound_of_uniqueAlong",
      "SunPeelingSchedule87e9.concrete_count_bound",
      "SunPeelingSchedule87e9.concrete_constraints",
      "SunPeelingSchedule87e9.certified_restoration",
      "SunPeelingSchedule87e9.certified_restoration_of_uniqueAlong",
      "SunPeelingSchedule87e9.concrete_constraints_of_compatibleAlong",
      "SunPeelingSchedule87e9.certified_restoration_of_reached"
    ],
    "strict": true
  }
]''')
SOURCES = tuple((entry["path"], entry["module"]) for entry in SOURCE_BINDINGS)
AUDIT_NAMES_BY_MODULE = {
    entry["module"]: tuple(entry["public_theorems"]) for entry in SOURCE_BINDINGS
}
EXPECTED_AUDIT_NAMES = tuple(
    name for _, module in SOURCES for name in AUDIT_NAMES_BY_MODULE[module]
)
STRICT_MODULES = {entry["module"] for entry in SOURCE_BINDINGS if entry["strict"]}
ALLOWED_LOCAL_IMPORTS = {
    "lemmas.SunDigitPeelingA639": set(),
    "lemmas.SunDigitPeelingCompositionA639": {"lemmas.SunDigitPeelingA639"},
    "lemmas.SunPeelingCertificateA639": set(),
    "lemmas.SunPeelingIteration87e9": {"lemmas.SunDigitPeelingCompositionA639"},
    "lemmas.SunPeelingSchedule87e9": {
        "lemmas.SunPeelingCertificateA639", "lemmas.SunPeelingIteration87e9"},
}
LEAN_RELEASE_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
HARNESS_PATH = "verification/pointwise-representability/session-87e9/verify.py"
MANIFEST_PATH = "verification/pointwise-representability/session-87e9/manifest.json"
WORKFLOW_PATH = ".github/workflows/sun-peeling-87e9.yml"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-DwarningAsError=true", "-DElab.async=false",
         "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096"]
STRICT_FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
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
    lean, leanchecker = lean_root / "bin/lean", lean_root / "bin/leanchecker"
    environment = dict(os.environ, LEAN_PATH=str(project), LEAN_NUM_THREADS="2")
    environment["PATH"] = str(lean_root / "bin") + os.pathsep + environment.get("PATH", "")
    environment.pop("LEAN_SYSROOT", None)
    receipt = {
        "kind": "source_bound_reverse_peeling_closure_kernel_replay",
        "session": SESSION,
        "started_utc": datetime.datetime.now(UTC).isoformat(),
        "state": "incomplete",
        "official_checker_run": False,
        "registered_problem_solved": False,
        "replay_scope": "Each full module and all of its imported constants are replayed "
                        "in a fresh environment by the official Lean leanchecker executable.",
        "external_verifier": False,
        "upstream_checker_acceptance": False,
        "source_manifest_expected": SOURCE_BINDINGS,
        "strict_modules": sorted(STRICT_MODULES),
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
            for stream_name, stream_bytes in (("stdout", out), ("stderr", err)):
                tail = stream_bytes[-32768:].decode("utf-8", errors="replace")
                print(label + " " + stream_name + " tail (at most 32768 raw bytes):", flush=True)
                print(tail, flush=True)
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
        committed_manifest = run(["git", "show", commit + ":" + MANIFEST_PATH], checkout,
                                 "committed-manifest")
        if committed_manifest != (checkout / MANIFEST_PATH).read_bytes():
            raise ValueError("Manifest bytes differ from the committed manifest")
        manifest = json.loads(committed_manifest)
        if manifest.get("session") != SESSION or manifest.get("sources") != SOURCE_BINDINGS:
            raise ValueError("Manifest differs from the verifier's exact source bindings")
        if manifest.get("verifier_sha256") != receipt["harness_sha256"]:
            raise ValueError("Manifest does not identify this exact verifier")
        if manifest.get("expected_public_theorem_count") != len(EXPECTED_AUDIT_NAMES):
            raise ValueError("Manifest theorem count differs")
        if manifest.get("allowed_axioms") != sorted(ALLOWED_AXIOMS):
            raise ValueError("Manifest axiom policy differs")
        receipt["manifest_git_blob"] = git_blob(committed_manifest)
        receipt["manifest_sha256"] = sha256(committed_manifest)
        committed_workflow = run(["git", "show", commit + ":" + WORKFLOW_PATH], checkout,
                                 "committed-workflow")
        if committed_workflow != (checkout / WORKFLOW_PATH).read_bytes():
            raise ValueError("Workflow bytes differ from the source commit")
        receipt["workflow_git_blob"] = git_blob(committed_workflow)
        receipt["workflow_sha256"] = sha256(committed_workflow)
        if manifest.get("workflow_sha256") != receipt["workflow_sha256"]:
            raise ValueError("Manifest does not identify the exact workflow")
        receipt["source_tree"] = run(["git", "rev-parse", "HEAD^{tree}"], checkout,
                                     "source-tree").decode().strip()
        receipt["lean_version"] = run([lean, "--version"], project, "lean-version").decode().strip()
        if ("version 4.33.1," not in receipt["lean_version"]
                or LEAN_RELEASE_COMMIT not in receipt["lean_version"]):
            raise ValueError("This verification requires the exact Lean 4.33.1 release commit")
        receipt["lean_binary_sha256"] = sha256(lean.read_bytes())
        receipt["leanchecker_binary_sha256"] = sha256(leanchecker.read_bytes())
        receipt["lean_release_sha256"] = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
        receipt["compiler_flags"] = FLAGS
        receipt["additional_strict_flags"] = STRICT_FLAGS
        receipt["lean_path"] = str(project)
        for number, (path, module) in enumerate(SOURCES, 1):
            raw = (checkout / path).read_bytes()
            pinned = run(["git", "show", commit + ":" + path], checkout,
                         "committed-source-" + str(number))
            if pinned != raw:
                raise ValueError("Working source differs from committed source: " + path)
            expected_source = SOURCE_BINDINGS[number - 1]
            if (git_blob(raw) != expected_source["git_blob"]
                    or sha256(raw) != expected_source["sha256"]
                    or len(raw) != expected_source["bytes"]):
                raise ValueError("Committed source does not match its immutable manifest pin: " + path)
            code = code_without_comments_or_strings(raw.decode())
            if re.search(r"\bset_option\s+(?:warningAsError|autoImplicit|relaxedAutoImplicit|Elab\.async)\b", code):
                raise ValueError("Source overrides a required compiler policy: " + path)
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b|#\s*(eval|exec)", code):
                raise ValueError("Source contains a prohibited proof bypass: " + path)
            imports = source_imports(code)
            for imported in imports:
                if imported == "Init" or imported.startswith("Init."):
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
                       "public_theorems": declared_names,
                       "compiler_flags": FLAGS + (STRICT_FLAGS if module in STRICT_MODULES else [])}
            receipt["sources"].append(binding)
            olean = destination.with_suffix(".olean")
            run([lean, *binding["compiler_flags"], "--json", "-o", olean, path], project,
                "compile-" + str(number))
            binding["olean_sha256"] = sha256(olean.read_bytes())
            binding["compiled_objects"] = {
                obj.relative_to(project).as_posix(): sha256(obj.read_bytes())
                for obj in sorted(destination.parent.glob(destination.stem + ".*"))
                if obj.is_file() and (".olean" in obj.name or obj.suffix == ".ilean")
            }
            if not binding["compiled_objects"]:
                raise ValueError("Compiler produced no objects: " + path)
            checkpoint()
            audit_lines = ["prelude"] + ["import " + module] + [""]
            expected = {}
            for name in AUDIT_NAMES_BY_MODULE[module]:
                audit_lines.append("#check @_root_." + name)
                type_line = len(audit_lines)
                audit_lines.append("#print axioms _root_." + name)
                expected[len(audit_lines)] = (name, type_line)
            audit_file = project / ("Sun87e9AxiomAudit" + str(number) + ".lean")
            audit_file.write_text("\n".join(audit_lines) + "\n")
            audit_raw = run([lean, *FLAGS, *STRICT_FLAGS, "--json", audit_file.name], project, "named-axiom-audit-" + str(number))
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
            binding["named_axiom_audit"] = "passed"
            raw = run([leanchecker, "--fresh", "--verbose", binding["module"]],
                      project, "fresh-kernel-replay-" + str(number))
            expected_marker = "replaying " + binding["module"] + " with --fresh"
            if expected_marker not in raw.decode():
                raise ValueError("Fresh replay did not identify the exact module")
            if sha256((project / binding["path"]).read_bytes()) != binding["sha256"]:
                raise ValueError("Source bytes changed during verification")
            if sha256((project / binding["path"]).with_suffix(".olean").read_bytes()) != binding["olean_sha256"]:
                raise ValueError("Compiled object changed during replay")
            for object_path, object_hash in binding["compiled_objects"].items():
                if sha256((project / object_path).read_bytes()) != object_hash:
                    raise ValueError("Compiled object or sidecar changed during replay: " + object_path)
            binding["fresh_kernel_replay"] = "passed"
            checkpoint()
        receipt["compiled_objects"] = {
            path.relative_to(project).as_posix(): sha256(path.read_bytes())
            for path in sorted(project.rglob("*"))
            if path.is_file() and (".olean" in path.name or path.suffix == ".ilean")
        }
        for binding in receipt["sources"]:
            if sha256((project / binding["path"]).read_bytes()) != binding["sha256"]:
                raise ValueError("Final source snapshot differs: " + binding["path"])
            for object_path, object_hash in binding["compiled_objects"].items():
                if sha256((project / object_path).read_bytes()) != object_hash:
                    raise ValueError("Final compiled-object snapshot differs: " + object_path)
        if len(receipt["sources"]) != len(SOURCES):
            raise ValueError("Not all source modules were compiled")
        if set(receipt["named_axioms"]) != set(EXPECTED_AUDIT_NAMES):
            raise ValueError("Not all named theorem audits were completed")
        if not all(entry.get("fresh_kernel_replay") == "passed" for entry in receipt["sources"]):
            raise ValueError("Not all fresh kernel replays were completed")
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

