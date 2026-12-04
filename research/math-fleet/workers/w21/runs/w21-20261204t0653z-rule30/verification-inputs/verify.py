#!/usr/bin/env python3
"""Check bounded Rule30 research modules against the canonical FC runtime.

This is a standalone research check, not the OMA submission checker. Even a
successful run never sets full_target_proved or supplies an official verdict.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import secrets
import shutil
import signal
import subprocess
import sys
import time


FORMAL_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
TARGET = "Rule30.centerColumn_not_eventually_periodic"
PACKET = "research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/verification-inputs"
WORKFLOW = ".github/workflows/w21-rule30-research-check.yml"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOT_TYPE = "(¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t)"
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
STARTED = time.monotonic()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes().decode("utf-8"))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True, timeout=60).strip()


def relative(name):
    path = Path(name)
    require(bool(name) and not path.is_absolute() and ".." not in path.parts,
            "unsafe relative path: " + name)
    return path


def check_file(root, name, expected):
    path = root / relative(name)
    require(path.is_file() and not path.is_symlink(), "missing regular file: " + name)
    require(path.resolve().is_relative_to(root.resolve()), "path escapes root: " + name)
    data = path.read_bytes()
    actual = {"path": name, "sha256": sha(data), "git_blob": blob(data), "bytes": len(data)}
    for key in ("sha256", "git_blob", "bytes"):
        if key in expected:
            require(expected[key] == actual[key], key + " mismatch: " + name)
    return actual


def strip_comments(source):
    """Remove nested Lean comments, retaining newlines; reject string literals.

    This packet admits ordinary theorem/definition source only. Strings, quoted
    identifiers, custom commands and elaborators are unnecessary here and are
    refused so candidate code cannot manufacture audit messages.
    """
    out, i, depth = [], 0, 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0:
                end = len(source)
            out.extend(" " * (end - i))
            i = end
        else:
            require(source[i] not in {'"', '«', '»'}, "candidate strings/quoted identifiers are disallowed")
            out.append(source[i])
            i += 1
    require(depth == 0, "unterminated Lean comment")
    return "".join(out)


def source_policy(data, expected_imports):
    source = strip_comments(data.decode("utf-8"))
    forbidden = r"\b(?:sorry|admit|axiom|axioms|native_decide|bv_decide|unsafe|run_tac|run_cmd|initialize|builtin_initialize|elab|elab_rules|macro|macro_rules|syntax|notation|scoped|infix|infixl|infixr|prefix|postfix|set_option|opaque|implemented_by|extern)\b"
    require(not re.search(forbidden, source), "candidate contains a disallowed proof or metaprogramming token")
    require("#" not in source and "skipKernelTC" not in source, "candidate contains a command/audit escape")
    imports = re.findall(r"(?m)^\s*import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source)
    require(imports == expected_imports, "candidate import list differs from manifest")
    require(len(re.findall(r"\bimport\b", source)) == len(imports), "nonstandard candidate import syntax")
    return {"imports": imports, "forbidden_tokens_found": [], "policy": "ordinary-declarations-v1"}


def validate_request(request):
    require(request.get("schema_version") == 1, "unsupported research request")
    require(request.get("scope") == "standalone_research_helpers", "wrong request scope")
    require(request.get("full_target_proved") is False and request.get("official_oma_verdict") is None,
            "research request misstates full-target status")
    require(request["target_id"] == TARGET and request["formal_commit"] == FORMAL_PIN, "wrong target/runtime pin")
    require(request["packet_path"] == PACKET and request["workflow_path"] == WORKFLOW, "wrong packet scope")
    require(request["formal_repository"] == "google-deepmind/formal-conjectures", "wrong canonical repository")
    modules = request["modules"]
    require(1 <= len(modules) <= 8, "empty or excessive module list")
    require(len({m["module"] for m in modules}) == len(modules), "duplicate candidate module")
    require(len({m["source_path"] for m in modules}) == len(modules), "duplicate candidate source")
    seen = set()
    for row in modules:
        require(NAME.fullmatch(row["module"]) and row["module"].startswith("W21Rule30."), "unsafe candidate module")
        relative(row["source_path"])
        require(row["source_path"].endswith(".lean"), "candidate is not Lean source")
        require(SHA256.fullmatch(row["sha256"]) and 0 < row["bytes"] <= 262144, "invalid candidate digest/size")
        for imported in row["imports"]:
            require(imported == "FormalConjectures.Other.Rule30" or imported == "Mathlib" or
                    imported.startswith("Mathlib.") or imported in seen, "unapproved or unordered import")
        seen.add(row["module"])
    declarations = request["declarations"]
    require(1 <= len(declarations) <= 64, "empty or excessive declaration list")
    require(len({d["name"] for d in declarations}) == len(declarations), "duplicate checked declaration")
    for row in declarations:
        require(NAME.fullmatch(row["name"]) and row["name"].startswith("MathFleetW21Rule30."), "unsafe declaration name")
        require(row["module"] in seen, "declaration has unknown module")
        require(isinstance(row["expected_type"], str) and 0 < len(row["expected_type"]) < 8192,
                "missing explicit expected declaration type")
        require(not re.search(r"\b(?:by|sorry|admit|axiom)\b|[\n\r#\"«»]|/-|--|:=", row["expected_type"]),
                "expected type must be a single pure expression")
    require(bool(request.get("milestone")), "missing substantive research milestone")
    require(request.get("resource_limits") == {"candidate_max_memory_mib": 12288, "host_reserve_mib": 1536,
            "import_probe_memory_mib": 6144, "import_probe_timeout_seconds": 60}, "unreviewed diagnostic/resource request")


def invoke(command, cwd, results, label, env, timeout):
    remaining = 4200 - (time.monotonic() - STARTED)
    require(remaining > 0, "global research verifier deadline exceeded")
    timeout = min(timeout, remaining)
    started = time.monotonic()
    resources_before = resource_snapshot()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
        timed_out = False
        try:
            rc = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            rc = 124
    record = {"argv": command, "cwd": str(cwd), "exit_code": rc, "timed_out": timed_out,
              "elapsed_seconds": round(time.monotonic() - started, 3), "timeout_seconds": round(timeout, 3),
              "resources_before": resources_before, "resources_after": resource_snapshot()}
    write_json(results / (label + ".invocation.json"), record)
    print(json.dumps({"stage": label, "exit_code": rc, "elapsed_seconds": record["elapsed_seconds"],
                      "timed_out": timed_out}, sort_keys=True), flush=True)
    return rc


def resource_snapshot():
    values = {}
    for name in ("/proc/meminfo", "/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current", "/sys/fs/cgroup/memory.peak"):
        path = Path(name)
        if path.is_file():
            values[name] = path.read_text().strip()
    values["children_maxrss_kib_through_this_point"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return values


def candidate_memory_limit(snapshot, request):
    total = re.search(r"(?m)^MemTotal:\s+(\d+) kB$", snapshot.get("/proc/meminfo", ""))
    require(total is not None, "cannot establish runner physical memory")
    memory_mib = int(total.group(1)) // 1024
    cgroup = snapshot.get("/sys/fs/cgroup/memory.max", "max")
    if cgroup.isdecimal():
        memory_mib = min(memory_mib, int(cgroup) // (1024 * 1024))
    resource_request = request["resource_limits"]
    ceiling = resource_request["candidate_max_memory_mib"]
    reserve = resource_request["host_reserve_mib"]
    require(ceiling == 12288 and reserve == 1536, "unreviewed memory ceiling or reserve")
    actual = min(ceiling, memory_mib - reserve)
    require(actual >= 6144, "runner lacks memory headroom for the reviewed baseline compiler allowance")
    return {"effective_host_memory_mib": memory_mib, "host_reserve_mib": reserve,
            "requested_candidate_ceiling_mib": ceiling, "selected_candidate_memory_mib": actual,
            "rationale": "Prior -M6144 run hit Lean's interpreter memory ceiling; retain host/cgroup headroom while diagnosing proof growth."}


def runtime_snapshot(formal, request):
    runtime = request["runtime"]
    require(git(formal, "rev-parse", "HEAD") == FORMAL_PIN, "canonical checkout commit changed")
    require(not git(formal, "diff", "--name-only", "HEAD", "--"), "modified tracked canonical source")
    require((formal / "lean-toolchain").read_text().strip() == runtime["lean_toolchain"], "wrong Lean toolchain")
    manifest = (formal / "lake-manifest.json").read_bytes()
    require(sha(manifest) == runtime["lake_manifest_sha256"], "dependency manifest changed")
    expected = runtime["packages"]
    require({p["name"]: p["rev"] for p in json.loads(manifest)["packages"]} == expected,
            "dependency lock does not match request")
    installed = {}
    for name, revision in expected.items():
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), "unsafe package name")
        package = formal / ".lake/packages" / name
        installed[name] = git(package, "rev-parse", "HEAD")
        require(installed[name] == revision, "installed dependency revision mismatch: " + name)
        require(not git(package, "diff", "--name-only", "HEAD", "--"), "modified tracked package source: " + name)
    canonical = check_file(formal, request["canonical_source"]["path"], request["canonical_source"])
    require(git(formal, "rev-parse", "HEAD:" + canonical["path"]) == canonical["git_blob"],
            "canonical Rule30 source is not the pinned Git blob")
    return {"formal_commit": FORMAL_PIN, "lean_toolchain": runtime["lean_toolchain"],
            "lake_manifest_sha256": sha(manifest), "packages": installed, "canonical_source": canonical}


def make_guard(request):
    lines = ["import FormalConjectures.Other.Rule30"] + ["import " + row["module"] for row in request["modules"]]
    lines += ["", "set_option autoImplicit false", "set_option relaxedAutoImplicit false", "",
              "-- Type identity only: this example does not prove the open conjecture.",
              "example : (type_of% @_root_." + TARGET + ") = " + ROOT_TYPE + " := rfl", ""]
    audits = []
    for row in request["declarations"]:
        lines += ["example : (" + row["expected_type"] + ") := @_root_." + row["name"],
                  "#check @_root_." + row["name"]]
        marker = "W21_RULE30_AUDIT_" + secrets.token_hex(16)
        marker_line = len(lines) + 1
        lines += ['#print "' + marker + '"', "#print axioms _root_." + row["name"], ""]
        audits.append({"name": row["name"], "expected_type": row["expected_type"], "nonce": marker,
                       "marker_line": marker_line, "report_line": marker_line + 1})
    return "\n".join(lines) + "\n", audits


def read_messages(path):
    messages = []
    for line in path.read_bytes().decode("utf-8").splitlines():
        if not line.strip():
            continue
        message = json.loads(line)
        require(isinstance(message, dict) and isinstance(message.get("data"), str), "non-message Lean stdout")
        require(message.get("severity") != "error", "Lean reported an error")
        messages.append(message)
    return messages


def inspect_audits(messages, audits, guard_path):
    def at(message, line):
        return (message.get("fileName") == str(guard_path) and message.get("severity") == "information"
                and not message.get("caption") and message.get("pos", {}).get("line") == line
                and message.get("pos", {}).get("column") == 0)
    results = []
    for audit in audits:
        markers = [i for i, m in enumerate(messages) if m["data"] == audit["nonce"] and at(m, audit["marker_line"])]
        require(len(markers) == 1, "missing/ambiguous position-bound nonce: " + audit["name"])
        reports = [(i, m) for i, m in enumerate(messages) if at(m, audit["report_line"])]
        require(len(reports) == 1 and reports[0][0] > markers[0], "missing/ambiguous final axiom report")
        report = reports[0][1]["data"].rstrip()
        quoted = re.escape("'" + audit["name"] + "'")
        if re.fullmatch(quoted + r" does not depend on any axioms", report):
            axioms = []
        else:
            match = re.fullmatch(quoted + r" depends on axioms: \[([^\]]*)\]", report, re.S)
            require(match is not None, "unexpected axiom report for " + audit["name"])
            axioms = sorted({a.strip() for a in match.group(1).split(",") if a.strip()})
        require(set(axioms) <= ALLOWED_AXIOMS, "forbidden proof axioms: " + ", ".join(set(axioms) - ALLOWED_AXIOMS))
        results.append({**audit, "axioms": axioms, "raw_report": report, "type_guard_compiled": True})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "formal", "results", "work"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    evidence, formal, results, work = [p.resolve() for p in (args.evidence, args.formal, args.results, args.work)]
    results.mkdir(parents=True, exist_ok=False)
    work.mkdir(parents=True, exist_ok=False)
    outcome = {"schema_version": 1, "target_id": TARGET, "scope": "standalone_research_helpers",
               "status": "infrastructure_fault", "research_kernel_checked": False,
               "full_target_proved": False, "official_oma_verdict": None, "upstream_merged": False,
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "started_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
    try:
        require(args.packet == PACKET, "wrong packet argument")
        base = evidence / PACKET
        request = read_json(base / "request.json")
        validate_request(request)
        evidence_head = git(evidence, "rev-parse", "HEAD")
        require(not os.environ.get("GITHUB_SHA") or evidence_head == os.environ["GITHUB_SHA"], "wrong evidence checkout")
        require(not git(evidence, "diff", "--name-only", "HEAD", "--"), "evidence checkout starts modified")
        outcome.update(evidence_commit=evidence_head, formal_commit=FORMAL_PIN, milestone=request["milestone"])
        for name in ("request.json", "verify.py"):
            shutil.copyfile(base / name, results / name)
        if (base / "provenance").is_dir():
            shutil.copytree(base / "provenance", results / "provenance")
        shutil.copyfile(evidence / WORKFLOW, results / "workflow.yml")
        require(sha((base / "inputs/runtime/elan-init.sh").read_bytes()) == request["runtime"]["elan_installer_sha256"],
                "archived installer hash mismatch")
        for name in ("lean-toolchain", "lake-manifest.json"):
            shutil.copyfile(formal / name, results / name)
        require(git(formal, "rev-parse", "HEAD") == FORMAL_PIN, "wrong canonical checkout")
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "canonical checkout starts modified")
        check_file(formal, request["canonical_source"]["path"], request["canonical_source"])
        archive = results / "canonical" / "Rule30.lean"
        archive.parent.mkdir(parents=True)
        shutil.copyfile(formal / request["canonical_source"]["path"], archive)
        require(sha((formal / "lake-manifest.json").read_bytes()) == request["runtime"]["lake_manifest_sha256"],
                "dependency manifest differs before acquisition")
        inputs, policies = [], []
        sources = work / "sources"
        out = work / "lib/lean"
        out.mkdir(parents=True)
        for row in request["modules"]:
            inputs.append(check_file(base, row["source_path"], row))
            data = (base / row["source_path"]).read_bytes()
            policies.append({"module": row["module"], **source_policy(data, row["imports"])})
            destination = sources.joinpath(*row["module"].split(".")).with_suffix(".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            archived = results / "sources" / row["source_path"]
            archived.parent.mkdir(parents=True, exist_ok=True)
            archived.write_bytes(data)
        write_json(results / "inputs-before.json", inputs)
        write_json(results / "source-policy.json", policies)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and k not in {"GIT_ASKPASS", "SSH_ASKPASS", "ELAN_TOOLCHAIN"}}
        env["ELAN_TOOLCHAIN"] = request["runtime"]["lean_toolchain"]
        env["LEAN_NUM_THREADS"] = "1"
        write_json(results / "resources-at-start.json", resource_snapshot())
        require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
                "pinned cache acquisition failed")
        before = runtime_snapshot(formal, request)
        write_json(results / "runtime-before.json", before)
        require(invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0, "cannot locate Lean")
        compiler = Path((results / "lean-location.stdout.log").read_text().strip())
        require(compiler.is_file(), "Lean compiler binary missing")
        compiler_sha = sha(compiler.read_bytes())
        require(compiler_sha == request["runtime"]["lean_binary_sha256_x86_64_linux"], "compiler binary differs from verified recipe")
        require(invoke([str(compiler), "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
        version = (results / "lean-version.stdout.log").read_text().strip()
        require(version == request["runtime"]["lean_version"], "Lean version/commit mismatch")
        write_json(results / "compiler.json", {"path": str(compiler), "sha256": compiler_sha, "version": version})
        require(invoke(["lake", "build", "FormalConjectures.Other.Rule30"], formal, results, "canonical-build", env, 1200) == 0,
                "canonical Rule30 module build failed")
        canonical_olean = formal / ".lake/build/lib/lean/FormalConjectures/Other/Rule30.olean"
        require(canonical_olean.is_file(), "canonical build did not produce its module")
        write_json(results / "canonical-build-output.json", {"path": str(canonical_olean), "sha256": sha(canonical_olean.read_bytes())})
        env["LEAN_PATH"] = os.pathsep.join([str(out), str(formal / ".lake/build/lib/lean")] +
            [str(formal / ".lake/packages" / name / ".lake/build/lib/lean") for name in sorted(request["runtime"]["packages"])])
        write_json(results / "compile-environment.json", {"LEAN_PATH": env["LEAN_PATH"], "LEAN_NUM_THREADS": "1",
                   "ELAN_TOOLCHAIN": env["ELAN_TOOLCHAIN"], "python_version": sys.version, "platform": sys.platform})
        # A bounded diagnostic only. It declares no theorem and confers no acceptance.
        probe = sources / "W21Rule30ImportProbe.lean"
        probe.write_text("import FormalConjectures.Other.Rule30\n", encoding="utf-8")
        shutil.copyfile(probe, results / "ImportProbe.lean")
        probe_command = [str(compiler), "--json", "-j1", "-M6144", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                         "--root=" + str(sources), str(probe)]
        probe_rc = invoke(probe_command, sources, results, "import-probe", env, 60)
        write_json(results / "import-probe-result.json", {"scope": "resource_diagnostic_only", "acceptance_meaning": None,
                   "exit_code": probe_rc, "memory_mib": 6144, "timeout_seconds": 60,
                   "source_sha256": sha(probe.read_bytes()), "full_target_proved": False})
        memory = candidate_memory_limit(resource_snapshot(), request)
        write_json(results / "candidate-memory-limit.json", memory)
        memory_flag = "-M" + str(memory["selected_candidate_memory_mib"])
        outputs = []
        outcome["status"] = "research_compile_failed"
        for index, row in enumerate(request["modules"]):
            source = sources.joinpath(*row["module"].split(".")).with_suffix(".lean")
            destination = out.joinpath(*row["module"].split(".")).with_suffix(".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            label = "module-" + str(index + 1)
            command = [str(compiler), "--json", "-j1", memory_flag, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                       "-Dprofiler=true", "-Dprofiler.threshold=20", "-Dtrace.profiler=true", "-Dtrace.profiler.threshold=20",
                       "--root=" + str(sources), "-o", str(destination), str(source)]
            require(invoke(command, sources, results, label, env, 300) == 0, "candidate module failed: " + row["module"])
            read_messages(results / (label + ".stdout.log"))
            require(destination.is_file(), "candidate compilation produced no olean")
            outputs.append({"module": row["module"], "olean_sha256": sha(destination.read_bytes())})
        write_json(results / "module-outputs.json", outputs)
        guard_text, audit_requests = make_guard(request)
        guard = sources / "W21Rule30Audit.lean"
        guard.write_text(guard_text, encoding="utf-8")
        shutil.copyfile(guard, results / "AuditGuard.lean")
        write_json(results / "audit-requests.json", audit_requests)
        command = [str(compiler), "--json", "-j1", memory_flag, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "--root=" + str(sources), str(guard)]
        outcome["status"] = "research_audit_failed"
        require(invoke(command, sources, results, "axiom-audit", env, 300) == 0, "explicit type/axiom guard failed")
        audited = inspect_audits(read_messages(results / "axiom-audit.stdout.log"), audit_requests, guard)
        write_json(results / "axiom-reports.json", audited)
        after_inputs = [check_file(base, r["source_path"], r) for r in request["modules"]]
        for row in request["modules"]:
            check_file(sources, row["module"].replace(".", "/") + ".lean", row)
        require(inputs == after_inputs, "candidate source changed during checking")
        write_json(results / "inputs-after.json", after_inputs)
        after = runtime_snapshot(formal, request)
        write_json(results / "runtime-after.json", after)
        require(before == after and sha(compiler.read_bytes()) == compiler_sha, "runtime changed during research checking")
        require(not git(evidence, "diff", "--name-only", "HEAD", "--"), "evidence changed during checking")
        outcome.update(status="research_kernel_checked", research_kernel_checked=True,
                       canonical_target_type_guard=True, checked_declarations=[x["name"] for x in audited],
                       axiom_union=sorted({a for x in audited for a in x["axioms"]}), lean_version=version)
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        outcome["completed_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        outcome["elapsed_seconds"] = round(time.monotonic() - STARTED, 3)
        write_json(results / "resources-at-end.json", resource_snapshot())
        write_json(results / "result.json", outcome)
        rows = [sha(p.read_bytes()) + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(rows) + "\n")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["research_kernel_checked"] else 1


if __name__ == "__main__":
    sys.exit(main())
