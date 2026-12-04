#!/usr/bin/env python3
"""Compile ordinary research helpers; this is never a root acceptance receipt."""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys

DRIVER_BLOB = "19033486cf2d715770470fe9f608583333422ede"
WORKFLOW = ".github/workflows/math-fleet-w23-research.yml"
TARGET = "oeis-a401119"
NAMESPACE = "MathFleet.W23.A401119"
MODULE_PREFIX = "FleetResearch.W23.A401119."
STATEMENT = "statements/oeis-a401119.lean"
STATEMENT_MODULE = "OMAStatements.S_oeis_a401119"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def strip_comments(s):
    # Outside comments, Lean reads «...» identifiers and "..." string literals before comment markers: `def «/-»`
    # is a definition, not the start of a comment (1 Dec: that desync hid a sorry and a forged axiom line from this
    # linter). Copy those tokens through verbatim so the text scanned here is the text Lean compiles.
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s[i] == "\u00ab":
            j = s.find("\u00bb", i + 1)
            if j < 0:
                raise ValueError("unterminated quoted identifier")
                return "".join(res)
            res.append(s[i:j + 1])
            i = j + 1
            continue
        if depth == 0 and s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            if j >= n:
                raise ValueError("unterminated string literal")
                return "".join(res)
            res.append(s[i:j + 1])
            i = j + 1
            continue
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            res.append(s[i])
        i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(res)


BANNED = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b", r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
    r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\binitialize\b", r"\bbuiltin_initialize\b",
    r"\brun_(cmd|elab|meta|tac)\w*", r"(?m)^run_\w+", r"\bin\s+run_\w+", r"\bby_elab\b", r"\battribute\b", r"\bdeclare_\w+",
    r"\bmeta\b", r"\bIO\b", r"\bd?simproc\w*", r"\bregister_\w+",
    r"\baddDecl\w*", r"\bwithOptions\b", r"\bskipKernel\w*", r"\bdebug\.", r"\bsorryAx\b",
    r"\b(Base|E)IO\b", r"\bunsafe\w*IO\b", r"MessageData", r"\b(MonadLog|logMessage)\b",
    r"\b(CommandElabM|CoreM|TermElabM|MetaM|TacticM)\b", r"\b(Repr|ToString|ToFormat)\s*\(?\s*((List|Array)\s*\(?\s*)?(Lean\.)?Name\b",
    r"\bexport\b[^()]*«", r"\bexport\b[^()]*\([^)]*(«|\b(solution|disproof|main)\b)",
    r"\bdbg\w*", r"\b(reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)\b", r"\bElab\.",
    r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", r"\bdecide\s*:=\s*true", r"\bimport\s+Lean\b",
    r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|show|time|output|widget|html|norm_num|simp|conv|"
    r"parse|test|explode|long_names|search|loogle|leansearch|moogle|import|min_imports|unused|sample|allow|define|stop|"
    r"count_heartbeats|adaptation_note|align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|trans|redundant)\w*",
]

def preflight(source, row, prior_modules):
    code = strip_comments(source)
    if any(char in code for char in ('"', "\0", "«", "»", "#")):
        raise ValueError("helper contains a string, quoted identifier, NUL, or command marker")
    for pattern in BANNED:
        match = re.search(pattern, code)
        if match:
            raise ValueError("forbidden helper syntax: " + repr(match.group(0)))
    if re.search(r"\b(private|protected|instance|abbrev|structure|class|inductive)\b", code):
        raise ValueError("this diagnostic format accepts named ordinary def/theorem/lemma declarations")
    for match in re.finditer(r"@\[(.*?)\]", code, re.S):
        if match.group(1).strip() not in ("simp", "local simp"):
            raise ValueError("unreviewed helper attribute")
    for match in re.finditer(r"\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?", code):
        name, value, local = match.group(2) or "", match.group(3) or "", match.group(4)
        if name not in ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize") or not value.isdigit() or not local:
            raise ValueError("only numeric local resource options are permitted")
    lines = [line.strip() for line in code.splitlines() if line.strip()]
    if not lines or lines[0] != "import " + STATEMENT_MODULE:
        raise ValueError("canonical statement must be the first import")
    imports = []
    body_started = False
    for line in lines:
        if re.match(r"import\b", line):
            if body_started:
                raise ValueError("imports must form the header")
            name = line.removeprefix("import ")
            if name != STATEMENT_MODULE and name not in prior_modules and not re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)*", name):
                raise ValueError("unreviewed helper import: " + name)
            imports.append(name)
        else:
            body_started = True
    if re.findall(r"(?m)^\s*namespace\s+(\S+)\s*$", code) != [NAMESPACE]:
        raise ValueError("helpers must use exactly the declared namespace")
    names = re.findall(r"(?m)^\s*(?:noncomputable\s+)?(?:def|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b", code)
    expected = [NAMESPACE + "." + name for name in names]
    if not expected or expected != row["guard_declarations"] or len(set(expected)) != len(expected):
        raise ValueError("guard list must enumerate all named declarations in source order")
    return {"module": row["module"], "imports": imports, "declarations": expected,
            "zero_holes_and_no_custom_axioms_scan": True,
            "scope": "research_preflight_only_not_official_lint"}


def compiler_messages(results, label):
    raw = (results / (label + ".stdout.log")).read_text(encoding="utf-8")
    messages = []
    for line in raw.splitlines():
        if line.strip():
            value = json.loads(line)
            if not isinstance(value, dict) or "severity" not in value or "data" not in value:
                raise ValueError("unrecognized compiler JSON in " + label)
            messages.append(value)
    return messages


def guard_reports(messages, declarations):
    reports = {}
    pattern = re.compile(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*", re.S)
    for message in messages:
        if message["severity"] != "information":
            raise ValueError("guard reported non-information diagnostic")
        match = pattern.fullmatch(message["data"])
        if match is None or match.group(1) not in declarations or match.group(1) in reports:
            raise ValueError("unexpected, missing, or duplicate axiom report")
        axioms = sorted({x.strip() for x in (match.group(3) or "").split(",") if x.strip()})
        if not set(axioms) <= ALLOWED_AXIOMS:
            raise ValueError("forbidden axioms for " + match.group(1) + ": " + ", ".join(axioms))
        reports[match.group(1)] = axioms
    if set(reports) != set(declarations):
        raise ValueError("incomplete guard reports")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    outcome = {"schema_version": 1, "scope": "research_helper_diagnostics",
               "status": "infrastructure_fault", "helper_diagnostic_passed": False,
               "official_checked": False, "root_theorem_proved": False, "upstream_changed": False,
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        if not re.fullmatch(r"research/math-fleet/workers/w23/runs/[A-Za-z0-9_.-]+", args.packet):
            raise ValueError("invalid packet path")
        base = evidence / args.packet
        if not base.resolve().is_relative_to(evidence):
            raise ValueError("packet escapes evidence")
        raw = (base / "verify.py").read_bytes()
        if hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != DRIVER_BLOB:
            raise ValueError("pinned verifier helper changed")
        sys.dont_write_bytecode = True
        spec = importlib.util.spec_from_file_location("pinned_verifier_helpers", base / "verify.py")
        v = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(v)
        require = v.require
        request = v.read_json(base / "request.json")
        require(request.get("schema_version") == 1 and request.get("mode") == "helper_diagnostic",
                "not a research helper manifest")
        require(request["target_id"] == TARGET and request["packet_path"] == args.packet,
                "target or packet mismatch")
        require(request["workflow_path"] == WORKFLOW, "workflow mismatch")
        require(request["checker_repository"] == "lefttosolve2/open-math-agents"
                and request["formal_repository"] == "google-deepmind/formal-conjectures", "repository mismatch")
        require(request["publication"] == {"new_pull_request": False, "publish_proof": False},
                "diagnostic harness cannot publish")
        for key in ("checker_commit", "formal_commit"):
            require(v.COMMIT.fullmatch(request[key]) is not None, "nonimmutable " + key)
        require(request["runtime"]["lean_toolchain"] == "leanprover/lean4:v4.33.1",
                "unreviewed Lean toolchain")
        require(1 <= len(request["sources"]) <= 4, "source count outside reviewed bound")
        require(request["limits"] == {"cache_seconds": 1200, "prerequisite_seconds": 300,
                                     "helper_seconds": 300, "guard_seconds": 90},
                "resource limits differ from review")
        evidence_head = v.git(evidence, "rev-parse", "HEAD")
        require(evidence_head == os.environ.get("GITHUB_SHA"), "evidence differs from triggering commit")
        require(v.git(checker, "rev-parse", "HEAD") == request["checker_commit"], "wrong canonical checkout")
        require(not v.git(checker, "diff", "--name-only", "HEAD", "--"), "canonical checkout modified")
        require(not v.git(formal, "diff", "--name-only", "HEAD", "--"), "runtime starts modified")
        require(v.read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == request["formal_commit"],
                "canonical catalog requires another runtime")
        statement = request["statement"]
        require(statement["path"] == STATEMENT and statement["module"] == STATEMENT_MODULE,
                "wrong prerequisite statement")
        require(statement["input_path"] == "inputs/" + STATEMENT, "wrong statement archive path")
        require(v.git(checker, "rev-parse", "HEAD:" + STATEMENT) == statement["git_blob"],
                "statement blob does not belong to pinned upstream")
        v.checked_file(checker, STATEMENT, statement)
        v.checked_file(base, statement["input_path"], statement)
        v.checked_file(base, "inputs/runtime/elan-init.sh",
                       {"sha256": request["runtime"]["elan_installer_sha256"]})
        for name in ("request.json", "research.py", "verify.py"):
            shutil.copyfile(base / name, results / name)
        shutil.copyfile(evidence / WORKFLOW, results / "workflow.yml")
        rows, prior, guard_names, scans = [], set(), [], []
        for row in request["sources"]:
            module = row["module"]
            require(re.fullmatch(re.escape(MODULE_PREFIX) + r"[A-Za-z][A-Za-z0-9_]*", module),
                    "helper outside reviewed module namespace")
            require(module != MODULE_PREFIX + "AxiomGuard" and module not in prior, "duplicate or reserved module")
            require(row["input_path"] == "inputs/" + module.replace(".", "/") + ".lean", "input path mismatch")
            require(0 < row["bytes"] <= 512 * 1024, "helper source exceeds reviewed cap")
            require(v.SHA256.fullmatch(row["sha256"]) and v.COMMIT.fullmatch(row["git_blob"]),
                    "invalid helper hash")
            require(isinstance(row["guard_declarations"], list) and 0 < len(row["guard_declarations"]) <= 64,
                    "empty or excessive guard list")
            require(all(re.fullmatch(re.escape(NAMESPACE) + r"\.[A-Za-z_][A-Za-z0-9_']*", n)
                        for n in row["guard_declarations"]), "invalid guard declaration")
            rows.append(v.checked_file(base, row["input_path"], row))
            scans.append(preflight((base / row["input_path"]).read_text(encoding="utf-8"), row, prior))
            prior.add(module)
            guard_names.extend(row["guard_declarations"])
        require(len(guard_names) == len(set(guard_names)), "duplicate declaration across helpers")
        v.write_json(results / "preflight.json", scans)
        v.write_json(results / "sources-before.json", rows)
        for row in [statement] + request["sources"]:
            dest = results / row["input_path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / row["input_path"], dest)
        outcome.update(evidence_commit=evidence_head, checker_commit=request["checker_commit"],
                       formal_commit=request["formal_commit"], target_id=TARGET,
                       request_sha256=v.digest((base / "request.json").read_bytes()),
                       statement_sha256=statement["sha256"], expected_guard_declarations=guard_names)
        env = {key: value for key, value in os.environ.items()
               if not key.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and key not in {"GIT_ASKPASS", "SSH_ASKPASS", "LEAN_PATH", "LEAN_SRC_PATH"}}
        v.write_json(results / "environment.json", {
            "runner_os": sys.platform, "python_version": sys.version,
            "environment_value_hashes": {k: v.digest(val.encode()) for k, val in sorted(env.items())}})
        with (formal / "research-runtime.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            require(v.git(formal, "rev-parse", "HEAD") == request["formal_commit"], "wrong formal commit")
            require(v.digest((formal / "lake-manifest.json").read_bytes()) == request["runtime"]["lake_manifest_sha256"],
                    "dependency lock differs before setup")
            require(v.invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
                    "pinned official cache setup failed")
            before = v.runtime_snapshot(formal, request)
            v.write_json(results / "runtime-before.json", before)
            require(v.invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
            version = (results / "lean-version.stdout.log").read_text()
            require("version 4.33.1" in version and request["runtime"]["lean_compiler_commit"][:8] in version,
                    "unexpected Lean compiler identity")
            require(v.invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0,
                    "compiler location failed")
            compiler = Path((results / "lean-location.stdout.log").read_text().strip())
            v.write_json(results / "compiler.json", {"path": str(compiler),
                         "sha256": v.digest(compiler.read_bytes()), "version": version.strip()})
            require(v.invoke(["lake", "env", "printenv", "LEAN_PATH"], formal, results, "lean-path", env, 60) == 0,
                    "Lake dependency search path unavailable")
            build = formal / ".lake/build/lib/lean"
            build.mkdir(parents=True, exist_ok=True)
            lean_env = dict(env)
            lean_env["LEAN_PATH"] = str(build) + os.pathsep + (results / "lean-path.stdout.log").read_text().strip()
            v.write_json(results / "compile-environment.json", {"LEAN_PATH": lean_env["LEAN_PATH"],
                         "compiler": str(compiler), "autoImplicit": False, "relaxedAutoImplicit": False})
            def compile_row(row, label, timeout):
                relative = row["module"].replace(".", "/") + ".lean"
                source = formal / relative
                output = build / (row["module"].replace(".", "/") + ".olean")
                require(not source.exists() and not output.exists(), "staging collision: " + relative)
                source.parent.mkdir(parents=True, exist_ok=True)
                output.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(base / row["input_path"], source)
                v.checked_file(formal, relative, row)
                command = [str(compiler), "--json", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                           "-o", str(output), relative]
                rc = v.invoke(command, formal, results, label, lean_env, timeout)
                messages = compiler_messages(results, label)
                record = {"module": row["module"], "source_sha256": row["sha256"], "source_git_blob": row["git_blob"],
                          "exit_code": rc, "output_present": output.is_file(), "messages": messages,
                          "stderr_empty": not (results / (label + ".stderr.log")).read_bytes()}
                if output.is_file():
                    record["olean_sha256"] = v.digest(output.read_bytes())
                v.write_json(results / (label + ".diagnostics.json"), record)
                return record
            prerequisite = compile_row(statement, "prerequisite", 300)
            require(prerequisite["exit_code"] == 0 and prerequisite["output_present"], "canonical prerequisite failed")
            require(all(m["severity"] in {"information", "warning"} for m in prerequisite["messages"]),
                    "canonical prerequisite reported errors")
            outcome["canonical_prerequisite_warnings"] = [m for m in prerequisite["messages"]
                                                          if m["severity"] == "warning"]
            outcome["canonical_prerequisite_is_unproved_statement"] = True
            compiled, passed_rows = [], []
            for index, row in enumerate(request["sources"], 1):
                record = compile_row(row, "helper-" + str(index), 300)
                record["clean"] = record["exit_code"] == 0 and record["output_present"] and record["stderr_empty"] and not record["messages"]
                compiled.append(record)
                if record["clean"]:
                    passed_rows.append(row)
            outcome["helpers"] = compiled
            checked_names = [name for row in passed_rows for name in row["guard_declarations"]]
            outcome["axiom_reports"] = {}
            if passed_rows:
                guard = "".join("import " + row["module"] + "\n" for row in passed_rows) + "\n"
                guard += "".join("#print axioms " + name + "\n" for name in checked_names)
                guard_path = formal / "FleetResearch/W23/A401119/AxiomGuard.lean"
                require(not guard_path.exists(), "guard source collision")
                guard_path.write_text(guard, encoding="utf-8")
                (results / "AxiomGuard.lean").write_text(guard, encoding="utf-8")
                outcome["guard_source_sha256"] = v.digest(guard.encode())
                rc = v.invoke([str(compiler), "--json", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                               "FleetResearch/W23/A401119/AxiomGuard.lean"],
                              formal, results, "axiom-guard", lean_env, 90)
                require(rc == 0 and not (results / "axiom-guard.stderr.log").read_bytes(), "axiom guard failed")
                outcome["axiom_reports"] = guard_reports(compiler_messages(results, "axiom-guard"), checked_names)
                v.write_json(results / "axiom-reports.json", outcome["axiom_reports"])
                require(guard_path.read_text(encoding="utf-8") == guard, "generated guard changed")
            after_rows = []
            for row in [statement] + request["sources"]:
                v.checked_file(base, row["input_path"], row)
                after_rows.append(v.checked_file(formal, row["module"].replace(".", "/") + ".lean", row))
            v.checked_file(checker, STATEMENT, statement)
            v.write_json(results / "staged-sources-after.json", after_rows)
            after = v.runtime_snapshot(formal, request)
            require(before == after, "runtime dependencies changed")
            v.write_json(results / "runtime-after.json", after)
            require(not v.git(formal, "diff", "--name-only", "HEAD", "--"), "tracked runtime source changed")
            require(not v.git(checker, "diff", "--name-only", "HEAD", "--"), "canonical checkout changed")
            all_clean = len(passed_rows) == len(request["sources"]) and set(outcome["axiom_reports"]) == set(guard_names)
            outcome["helper_diagnostic_passed"] = all_clean
            outcome["status"] = "helper_diagnostic_passed" if all_clean else "helper_compile_failed"
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        (results / "result.json").write_text(json.dumps(outcome, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        sums = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(sums) + "\n", encoding="utf-8")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["helper_diagnostic_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
