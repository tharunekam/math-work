#!/usr/bin/env python3
"""Exact Nat value identities only. No row closure or OMA.solution is asserted."""

import hashlib
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path.cwd().resolve()
PACKAGE = Path(__file__).resolve().parent
HARNESS = ROOT / "harness"
RESULT = ROOT / "result"
MODULES = RESULT / "modules"
MANIFEST = json.loads((PACKAGE / "manifest.json").read_text(encoding="utf-8"))
SESSION = "sess-20261214-0606-b3e8"
NAMESPACE = "E1052H3B3e8.NumericSuffix"
ORDER = ["PureNumericDefault", "NumericSuffixB3e8", "NumericSuffixContractsB3e8",
         "NumericSuffixTablesB3e8", "NumericSuffixTableContractsB3e8"]
TABLE_NAMES = ["ordinary" + str(i) for i in range(22)] + ["sixHoles0", "sixHoles1"]
TABLE_LENGTHS = [40] * 21 + [9, 40, 33]
CORE_SHA = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
CORE_BLOB = "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TIMEOUT = 600
CONS_CONGR = """private theorem congrArg2 {α β γ : Type} (f : α → β → γ)
    {a b : α} {c d : β} (hab : a = b) (hcd : c = d) :
    f a c = f b d := by
  cases hab
  cases hcd
  rfl

"""


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_blob(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def record(path):
    path = Path(path)
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}


def write_json(name, value):
    RESULT.mkdir(exist_ok=True)
    (RESULT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(*args):
    return subprocess.check_output(["git", "-C", str(HARNESS), *args], text=True).strip()


def command(name, argv, cwd=ROOT, env=None):
    """Retain raw streams, elapsed time, actual child exit, and explicit timeout status."""
    RESULT.mkdir(exist_ok=True)
    receipts_path = RESULT / "commands.json"
    receipts = json.loads(receipts_path.read_text()) if receipts_path.exists() else []
    need(not any(r["name"] == name for r in receipts), "duplicate command stage: " + name)
    stdout_path, stderr_path = [RESULT / (name + "." + x) for x in ["stdout", "stderr"]]
    started = datetime.now(timezone.utc).isoformat()
    begin = time.monotonic()
    resource_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    actual_env = dict(os.environ if env is None else env)
    timed_out = False
    spawn_error = None
    exit_code = None
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        try:
            process = subprocess.Popen(list(map(str, argv)), cwd=cwd, env=actual_env,
                                       stdout=stdout, stderr=stderr, start_new_session=True)
        except OSError as error:
            spawn_error = repr(error)
        else:
            try:
                exit_code = process.wait(timeout=TIMEOUT)
            except subprocess.TimeoutExpired:
                timed_out = True
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    exit_code = process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    exit_code = process.wait()
    resource_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    resources_path = RESULT / (name + ".resources.json")
    resources_path.write_text(json.dumps({
        "elapsed_seconds": time.monotonic() - begin,
        "child_user_cpu_seconds": resource_after.ru_utime - resource_before.ru_utime,
        "child_system_cpu_seconds": resource_after.ru_stime - resource_before.ru_stime,
        "child_maxrss_cumulative_kib": resource_after.ru_maxrss,
        "maxrss_note": "RUSAGE_CHILDREN maximum across this driver process; not a per-command peak",
        "actual_exit_code": exit_code, "terminated_by_harness": timed_out
    }, indent=2, sort_keys=True) + "\n")
    row = {"name": name, "argv": list(map(str, argv)), "cwd": str(cwd),
           "started_utc": started, "elapsed_seconds": time.monotonic() - begin,
           "timeout_seconds": TIMEOUT, "terminated_by_harness": timed_out,
           "exit_code": exit_code, "spawn_error": spawn_error,
           "stdout": record(stdout_path), "stderr": record(stderr_path),
           "resources": record(resources_path),
           "LEAN_PATH": actual_env.get("LEAN_PATH"),
           "LEAN_NUM_THREADS": actual_env.get("LEAN_NUM_THREADS")}
    receipts.append(row)
    write_json("commands.json", receipts)
    print(json.dumps(row), flush=True)
    if exit_code != 0 or timed_out or spawn_error:
        print(stdout_path.read_text(errors="replace")[-12000:], flush=True)
        print(stderr_path.read_text(errors="replace")[-4000:], flush=True)
    need(not timed_out and spawn_error is None and exit_code == 0,
         name + " failed; actual exit=" + str(exit_code) + ", timed_out=" + str(timed_out))
    return row


def table_source(text, expression_parser):
    pattern = r"(?m)^def\s+(ordinary\d+|sixHoles\d+)\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]"
    found = list(re.finditer(pattern, text))
    need([m[1] for m in found] == TABLE_NAMES, "the exact 24 original table names/order are required")
    rows = []
    table_records = []
    for match, count in zip(found, TABLE_LENGTHS):
        cells = [s.strip() for s in match[2].split(",") if s.strip()]
        need(len(cells) == count, "table length: " + match[1])
        entries = [expression_parser(s) for s in cells]
        table_records.append({"name": match[1], "first": len(rows), "count": count})
        rows.extend(entries)
    need(len(rows) == 922, "exact 922-cell coverage")
    return rows, table_records


def literal(text):
    need(re.fullmatch(r"0x[0-9a-fA-F]+", text) is not None, "expected hexadecimal Nat literal")
    return int(text, 16)


def inspect_sources(directory):
    expected_files = {module + ".lean" for module in ORDER}
    need(set(MANIFEST["sources"]) == expected_files, "five-source manifest set")
    need({p.name for p in directory.iterdir()} == expected_files, "unlisted or missing source")
    contents = {}
    bindings = []
    allowed_imports = set(ORDER)
    for name in sorted(expected_files):
        path = directory / name
        need(path.is_file() and not path.is_symlink(), "regular source file required: " + name)
        binding = MANIFEST["sources"][name]
        need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"],
             "source byte binding: " + name)
        code = path.read_text(encoding="utf-8")
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", code),
             "forbidden proof escape: " + name)
        need(not re.search(r"(?m)^\s*(?:opaque|macro|elab|run_cmd|initialize)\b", code),
             "unreviewed extension: " + name)
        need(not re.search(r"\bOMA\.solution\b", code), "unexpected solution declaration")
        need('"' not in code, "string literal in numerical source: " + name)
        for imported in re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", code):
            need(imported == "Init" or imported.startswith("Init.") or imported in allowed_imports,
                 "unreviewed import: " + imported)
        contents[name] = code
        bindings.append({"name": name, "git_blob": git_blob(path), **record(path)})
    core = directory / "PureNumericDefault.lean"
    need(sha(core) == CORE_SHA and git_blob(core) == CORE_BLOB and core.stat().st_size == 350975,
         "immutable original numeric core")
    originals, tables = table_source(contents["PureNumericDefault.lean"], literal)

    definitions = {}
    def_pattern = (r"(?m)^def\s+c(\d+)\s*\(\s*n\s*:\s*Nat\s*\)\s*:\s*Nat\s*:=\s*"
                   r"n\s*/\s*128\s*\*\s*(0x[0-9a-fA-F]+)\s*\+\s*(0x[0-9a-fA-F]+)"
                   r"\s*\+\s*n\s*%\s*128\s*$")
    matches = list(re.finditer(def_pattern, contents["NumericSuffixB3e8.lean"]))
    need([int(m[1]) for m in matches] == list(range(25)), "exact 25 decoder definitions")
    need(len(re.findall(r"(?m)^def\b", contents["NumericSuffixB3e8.lean"])) == 25,
         "unparsed decoder definition")
    for match in matches:
        multiplier, constant = int(match[2], 16), int(match[3], 16)
        need(multiplier >= 128 and multiplier & (multiplier - 1) == 0, "suffix power of two")
        need(constant % 128 == 0 and 0 <= constant < multiplier, "suffix constant bounds")
        definitions[int(match[1])] = (multiplier, constant)

    def evaluate(expression):
        normalized = " ".join(expression.split())
        if re.fullmatch(r"0x[0-9a-fA-F]+", normalized):
            return {"expression": normalized, "value": int(normalized, 16)}
        match = re.fullmatch(r"c(\d+)\s+(0x[0-9a-fA-F]+)", normalized)
        need(match is not None and int(match[1]) in definitions, "unparsed table expression")
        number = int(match[2], 16)
        multiplier, constant = definitions[int(match[1])]
        value = (number // 128) * multiplier + constant + number % 128
        return {"expression": normalized, "value": value}

    encoded, encoded_tables = table_source(contents["NumericSuffixTablesB3e8.lean"], evaluate)
    need(tables == encoded_tables, "table names/order/partition changed")
    need([entry["value"] for entry in encoded] == originals, "exact original Nat value mismatch")
    scalar_code = contents["NumericSuffixContractsB3e8.lean"]
    scalar_pattern = (r"(?m)^theorem\s+r(\d+)\s*:\s*\(\s*([^:\n]+)\s*:\s*Nat\s*\)"
                      r"\s*=\s*(0x[0-9a-fA-F]+)\s*:=\s*by\s+decide\s+\+kernel\s*$")
    scalar_matches = list(re.finditer(scalar_pattern, scalar_code))
    need([int(m[1]) for m in scalar_matches] == list(range(922)), "exact 922 scalar theorem names")
    need(len(re.findall(r"(?m)^theorem\b", scalar_code)) == 922, "unparsed scalar theorem")
    for index, match in enumerate(scalar_matches):
        expression = evaluate(match[2])
        need(expression["expression"] == encoded[index]["expression"],
             "scalar proof/table expression mismatch: " + str(index))
        need(expression["value"] == originals[index] == int(match[3], 16),
             "scalar proof/original value mismatch: " + str(index))

    table_code = contents["NumericSuffixTableContractsB3e8.lean"]
    need(table_code.count(CONS_CONGR) == 1, "exact equality-induction helper required")
    need(len(re.findall(r"(?m)^private theorem\b", table_code)) == 1,
         "exactly one reviewed private congruence helper")
    table_pattern = (r"(?ms)^theorem\s+([A-Za-z0-9_]+)_exact\s*:\s*"
                     r"Tables\.([A-Za-z0-9_]+)\s*=\s*WitegNumericInstructions\.([A-Za-z0-9_]+)"
                     r"\s*:=\s*(.*?)(?=^theorem\b|^end\b|^#print\b|\Z)")
    table_matches = list(re.finditer(table_pattern, table_code))
    need([m[1] for m in table_matches] == TABLE_NAMES, "exact 24 table theorem names")
    need(len(re.findall(r"(?m)^theorem\b", table_code)) == 24, "unparsed table theorem")
    for table, match in zip(tables, table_matches):
        need(match[1] == match[2] == match[3] == table["name"], "exact table equality type")
        uses = [int(s) for s in re.findall(r"\bContracts\.r(\d+)\b", match[4])]
        need(uses == list(range(table["first"], table["first"] + table["count"])),
             "table proof omits/reorders scalar contracts: " + table["name"])
    expected_audits = [NAMESPACE + ".TableContracts." + name + "_exact" for name in TABLE_NAMES]
    printed_audits = re.findall(r"(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$", table_code)
    need(printed_audits == expected_audits, "all 24 fully-qualified table axiom audits are mandatory")
    need(sum(t["count"] for t in tables) == 922, "transitive axiom coverage of all 922 scalar proofs")
    summary = {"sources": bindings, "decoder_count": 25, "scalar_identity_count": 922,
               "table_identity_count": 24, "tables": tables, "all_original_Nat_values_equal": True,
               "private_helper": {"name": "congrArg2", "sha256": digest(CONS_CONGR.encode("utf-8"))},
               "all_scalar_indices_covered_by_table_audits": True,
               "numerical_source_contains_strings": False,
               "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None}
    return summary, encoded, originals


def make_type_guard(encoded, originals):
    lines = ["import NumericSuffixTableContractsB3e8",
             "set_option maxRecDepth 100000",
             "namespace E1052H3B3e8.NumericSuffix.TypeGuard", ""]
    for index, (entry, value) in enumerate(zip(encoded, originals)):
        expression = entry["expression"]
        if expression.startswith("c"):
            expression = NAMESPACE + "." + expression
        lines.append("example : (" + expression + " : Nat) = " + hex(value) + " :=")
        lines.append("  @" + NAMESPACE + ".Contracts.r" + str(index))
    for name in TABLE_NAMES:
        lines.append("example : " + NAMESPACE + ".Tables." + name +
                     " = WitegNumericInstructions." + name + " :=")
        lines.append("  @" + NAMESPACE + ".TableContracts." + name + "_exact")
    lines.extend(["", "end E1052H3B3e8.NumericSuffix.TypeGuard", ""])
    lines.extend("#print axioms " + NAMESPACE + ".TableContracts." + name + "_exact" for name in TABLE_NAMES)
    return "\n".join(lines) + "\n"


def source():
    need(MANIFEST["session_id"] == SESSION, "session binding")
    need(MANIFEST["repository"] == "tharunekam/math-work", "repository manifest binding")
    need(MANIFEST["branch"] == "swarm/problem-Erdos1052.erdos_1052", "branch manifest binding")
    need(MANIFEST["compile_order"] == ORDER, "compile order binding")
    need(MANIFEST["timeout_seconds"] == TIMEOUT, "actual command deadline binding")
    need(os.environ.get("GITHUB_REPOSITORY") == MANIFEST["repository"], "event repository binding")
    need(os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"], "event branch binding")
    need(PACKAGE == HARNESS / MANIFEST["package_path"], "package location binding")
    head = git("rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "event commit binding")
    owned = [PACKAGE / "check.py", PACKAGE / "manifest.json", HARNESS / MANIFEST["workflow_path"]]
    owned += sorted((PACKAGE / "sources").iterdir())
    for path in owned:
        need(path.is_file() and not path.is_symlink(), "regular checked-out input required")
        rel = str(path.relative_to(HARNESS))
        need(git_blob(path) == git("rev-parse", "HEAD:" + rel), "checked-out file differs: " + rel)
    audited, encoded, originals = inspect_sources(PACKAGE / "sources")
    need(not MODULES.exists(), "fresh module directory required")
    MODULES.mkdir(parents=True)
    for module in ORDER:
        shutil.copyfile(PACKAGE / "sources" / (module + ".lean"), MODULES / (module + ".lean"))
    guard = MODULES / "NumericSuffixTypeGuardB3e8.lean"
    guard.write_text(make_type_guard(encoded, originals), encoding="utf-8")
    need(sha(guard) == MANIFEST["type_guard_sha256"], "deterministic exact type guard binding")
    for name in ["check.py", "manifest.json"]:
        shutil.copyfile(PACKAGE / name, RESULT / name)
    shutil.copyfile(HARNESS / MANIFEST["workflow_path"], RESULT / "workflow.yml")
    write_json("source-binding.json", {
        "session_id": SESSION, "harness_commit": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "manifest": record(PACKAGE / "manifest.json"), "driver": record(PACKAGE / "check.py"),
        "workflow": record(HARNESS / MANIFEST["workflow_path"]),
        "source_audit": audited, "generated_exact_type_guard": record(guard),
        "type_guard_scalar_examples": 922, "type_guard_table_examples": 24,
        "full_H3_proof": False, "stock_verdict": None})
    write_json("status.json", {"status": "SOURCE_BOUND_LEAN_PENDING", "session_id": SESSION,
               "identities_verified_by_Lean": False, "full_H3_proof": False, "stock_verdict": None})


def install():
    need((RESULT / "source-binding.json").is_file(), "source gate must pass first")
    need(MANIFEST["lean_version"] == "4.33.1" and
         MANIFEST["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6", "Lean version pin")
    need(MANIFEST["lean_url"] == "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst",
         "official archive URL")
    need(MANIFEST["lean_archive_sha256"] ==
         "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235", "archive SHA256 pin")
    directory = Path(os.environ["RUNNER_TEMP"]).resolve()
    archive = directory / "lean-numeric-suffix-b3e8.tar.zst"
    installation = directory / "lean-4.33.1-linux"
    need(not installation.exists(), "fresh compiler installation required")
    command("download-compiler", ["curl", "--fail", "--location", "--retry", "3",
                                 "--output", archive, MANIFEST["lean_url"]])
    need(archive.stat().st_size == 570405234 and sha(archive) == MANIFEST["lean_archive_sha256"],
         "compiler archive bytes/hash")
    write_json("compiler-archive.json", {"url": MANIFEST["lean_url"], **record(archive)})
    command("extract-compiler", ["tar", "--zstd", "-xf", archive, "-C", directory])
    bin_dir = installation / "bin"
    need((bin_dir / "lean").is_file() and (bin_dir / "leanchecker").is_file(),
         "compiler/checker installation")
    env = dict(os.environ)
    env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
    command("lean-version", [bin_dir / "lean", "--version"], env=env)
    version = (RESULT / "lean-version.stdout").read_text()
    need("Lean (version 4.33.1, " in version and MANIFEST["lean_commit"] in version, "compiler identity")
    need((RESULT / "lean-version.stderr").read_bytes() == b"", "compiler version standard error")
    write_json("executables.json", {name: record(bin_dir / name) for name in ["lean", "leanchecker"]})
    with Path(os.environ["GITHUB_PATH"]).open("a") as stream:
        stream.write(str(bin_dir) + "\n")
    archive.unlink()


def check_messages(module):
    stdout = RESULT / ("compile-" + module + ".stdout")
    messages = [json.loads(line) for line in stdout.read_text().splitlines() if line.strip()]
    need(all(m.get("severity") == "information" for m in messages),
         "noninformational compiler diagnostic: " + module)
    need((RESULT / ("compile-" + module + ".stderr")).read_bytes() == b"",
         "compiler standard error: " + module)
    audits = []
    source_path = MODULES / (module + ".lean")
    for line_number, line in enumerate(source_path.read_text().splitlines(), 1):
        if not line.startswith("#print axioms "):
            continue
        name = line.removeprefix("#print axioms ").strip()
        need(re.fullmatch(r"[A-Za-z0-9_.]+", name) is not None, "unparsed axiom audit name")
        matches = [m for m in messages if m.get("data", "").startswith("'" + name + "' ")
                   and Path(m.get("fileName", "")).name == source_path.name
                   and m.get("pos", {}).get("line") == line_number
                   and m.get("pos", {}).get("column") == 0]
        need(len(matches) == 1, "exact-position named axiom report: " + name)
        report = " ".join(matches[0]["data"].split())
        axioms = set()
        if report != "'" + name + "' does not depend on any axioms":
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            need(match is not None, "malformed axiom report: " + name)
            axioms = {s.strip() for s in match[1].split(",") if s.strip()}
        need(axioms <= ALLOWED_AXIOMS, "unapproved axiom: " + report)
        audits.append({"module": module, "name": name, "source_line": line_number,
                       "axioms": sorted(axioms), "report": report})
    need(len(messages) == len(audits), "unexpected compiler information: " + module)
    return audits


def check():
    binding = json.loads((RESULT / "source-binding.json").read_text())
    need(binding["harness_commit"] == os.environ.get("GITHUB_SHA"), "checking another event's sources")
    need(sha(PACKAGE / "check.py") == binding["driver"]["sha256"], "driver changed")
    need(sha(PACKAGE / "manifest.json") == binding["manifest"]["sha256"], "manifest changed")
    binaries = json.loads((RESULT / "executables.json").read_text())
    for name in ["lean", "leanchecker"]:
        need(Path(shutil.which(name)).resolve() == Path(binaries[name]["path"]).resolve(),
             "executable resolution changed: " + name)
        need(sha(binaries[name]["path"]) == binaries[name]["sha256"], "executable bytes changed")
    env = dict(os.environ)
    env["LEAN_PATH"] = str(MODULES)
    env["LEAN_NUM_THREADS"] = "1"
    audits = []
    objects = []
    compile_order = ORDER + ["NumericSuffixTypeGuardB3e8"]
    for module in compile_order:
        source_path = MODULES / (module + ".lean")
        expected = (binding["generated_exact_type_guard"]["sha256"] if module not in ORDER else
                    MANIFEST["sources"][source_path.name]["sha256"])
        need(sha(source_path) == expected, "module input changed: " + module)
        object_path = MODULES / (module + ".olean")
        need(not object_path.exists(), "preexisting object: " + module)
        command("compile-" + module, ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                "-M3500", "--json", "-o", object_path, source_path], cwd=MODULES, env=env)
        audits.extend(check_messages(module))
        need(object_path.is_file() and object_path.stat().st_size > 0, "missing object: " + module)
        object_before = sha(object_path)
        command("kernel-" + module, ["leanchecker", "-v", module], cwd=MODULES, env=env)
        need((RESULT / ("kernel-" + module + ".stderr")).read_bytes() == b"", "kernel standard error")
        need("replaying " + module in
             (RESULT / ("kernel-" + module + ".stdout")).read_text().splitlines(), "kernel replay marker")
        need(sha(object_path) == object_before, "kernel replay changed object")
        objects.extend(record(p) for p in sorted(MODULES.glob(module + ".olean*")))
    expected_names = {NAMESPACE + ".TableContracts." + name + "_exact" for name in TABLE_NAMES}
    for module in ["NumericSuffixTableContractsB3e8", "NumericSuffixTypeGuardB3e8"]:
        seen = [a["name"] for a in audits if a["module"] == module]
        need(len(seen) == 24 and set(seen) == expected_names, "complete 24-table axiom coverage")
    commands = json.loads((RESULT / "commands.json").read_text())
    wanted = {prefix + module for module in compile_order for prefix in ["compile-", "kernel-"]}
    finished = {row["name"] for row in commands if row["exit_code"] == 0 and not row["terminated_by_harness"]}
    need(wanted <= finished, "all twelve strict compile/kernel stages must pass")
    write_json("status.json", {
        "status": "EXACT_NUMERIC_VALUES_VERIFIED", "session_id": SESSION,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "compiler_archive_sha256": MANIFEST["lean_archive_sha256"],
        "commands_sha256_at_acceptance": sha(RESULT / "commands.json"),
        "identity_counts": {"scalar": 922, "table": 24},
        "identities_verified_by_Lean": True,
        "strict_warning_check": True, "synchronous_elaboration": True,
        "fresh_objects": True, "independent_kernel_replay_modules": compile_order,
        "exact_type_guards": {"scalar": 922, "table": 24},
        "axiom_audits": audits, "objects": objects,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    print((RESULT / "status.json").read_text(), flush=True)


def collect():
    """Exact bounded text transport; failure never changes the independent proof status."""
    RESULT.mkdir(exist_ok=True)
    candidates = sorted(p for p in RESULT.iterdir()
                        if p.is_file() and not p.is_symlink()
                        and (p.suffix in {".json", ".stdout", ".stderr", ".py", ".yml"}))
    guard = MODULES / "NumericSuffixTypeGuardB3e8.lean"
    if guard.is_file() and not guard.is_symlink():
        candidates.append(guard)
    payload = {}
    index = {}
    for path in candidates:
        if path.name == "evidence-transport.json":
            continue
        raw = path.read_bytes()
        exact_text = raw.decode("utf-8", errors="strict")
        need(exact_text.encode("utf-8") == raw, "text transport roundtrip: " + path.name)
        relative = str(path.relative_to(RESULT))
        payload[relative] = exact_text
        index[relative] = {"bytes": len(raw), "sha256": digest(raw)}
    commands_path = RESULT / "commands.json"
    validated_streams = 0
    if commands_path.is_file():
        for row in json.loads(payload["commands.json"]):
            for field in ["stdout", "stderr", "resources"]:
                binding = row[field]
                path = Path(binding["path"]).resolve()
                need(path.is_relative_to(RESULT) and path.is_file() and not path.is_symlink(),
                     "recorded stream outside result directory")
                relative = str(path.relative_to(RESULT))
                need(relative in index, "recorded stream missing from text transport: " + relative)
                need(index[relative]["bytes"] == binding["bytes"] and
                     index[relative]["sha256"] == binding["sha256"],
                     "recorded stream hash changed: " + relative)
                validated_streams += 1
    indexed_json = json.dumps(payload, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    receipt = {"schema": "e1052-numeric-suffix-text-evidence-v2",
               "indexed_payload_bytes": len(indexed_json.encode("utf-8")),
               "indexed_payload_sha256": digest(indexed_json.encode("utf-8")),
               "file_count": len(payload), "files": index,
               "validated_command_streams": validated_streams,
               "limit_bytes": 1000000, "strict_utf8_roundtrip": True,
               "transport_only": True, "proof_status_file": "status.json"}
    write_json("evidence-transport.json", receipt)
    payload["evidence-transport.json"] = (RESULT / "evidence-transport.json").read_bytes().decode("utf-8")
    exact_json = json.dumps(payload, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    size = len(exact_json.encode("utf-8"))
    need(size <= 1000000, "text evidence exceeds 1,000,000-byte transport limit; full artifact retained")
    print("H3_SUFFIX_EVIDENCE_JSON=" + exact_json, flush=True)


if __name__ == "__main__":
    need(__debug__, "optimized Python is not permitted")
    if len(sys.argv) == 2 and sys.argv[1] == "draft":
        audited, encoded, originals = inspect_sources(PACKAGE / "sources")
        guard = make_type_guard(encoded, originals).encode()
        print(json.dumps({"status": "DRAFT_SOURCE_VALIDATED_ONLY", "audit": audited,
                          "generated_type_guard_bytes": len(guard),
                          "generated_type_guard_sha256": digest(guard)}, indent=2))
        raise SystemExit(0)
    modes = {"source": source, "install": install, "check": check, "collect": collect}
    need(len(sys.argv) == 2 and sys.argv[1] in modes, "usage: check.py source|install|check|collect|draft")
    try:
        modes[sys.argv[1]]()
    except Exception as error:
        write_json("failure-" + sys.argv[1] + ".json", {
            "stage": sys.argv[1], "error": repr(error), "session_id": SESSION,
            "identities_verified_by_Lean": False, "full_H3_proof": False, "stock_verdict": None})
        raise
