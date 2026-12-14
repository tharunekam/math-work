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
NAMESPACE = "E1052H3B3e8.NumericPacking"
ORDER = ["PureNumericDefault", "NumericPackingB3e8", "NumericPackingContractsB3e8",
         "NumericPackingTablesB3e8", "NumericPackingTableContractsB3e8"]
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

PACKING_HELPER_TEMPLATE = "import Init\n\n/-! Exact natural-number certificate representation.\nSession sess-20261214-0606-b3e8. Original certificates retain their authorship.\nThe decoder uses only natural-number arithmetic and structural recursion. -/\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace E1052H3B3e8.NumericPacking\n\ndef unpack (fuel code : Nat) : Nat :=\n  match fuel with\n  | 0 => 0\n  | k+1 => if code <= 1 then 0 else\n      let z := ({DICTIONARY} >>> (36 * (code % 512))) % 0x1000000000\n      (z >>> 4) + (unpack k (code >>> 9) <<< (4 * (z % 16)))\ndef d (code : Nat) : Nat := unpack (Nat.log2 code + 1) code\n\nend E1052H3B3e8.NumericPacking\n"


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
        need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"] and
             git_blob(path) == binding["git_blob"], "source byte binding: " + name)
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
    helper = contents["NumericPackingB3e8.lean"]
    dictionaries = re.findall(r"let z := \((0x[0-9a-f]+) >>>", helper)
    need(len(dictionaries) == 1, "exact one packed Nat dictionary")
    need(helper == PACKING_HELPER_TEMPLATE.replace("{DICTIONARY}", dictionaries[0]),
         "exact reviewed Nat structural decoder")
    dictionary = literal(dictionaries[0])
    need(dictionary >> (36 * 512) == 0, "512 packed dictionary entries")
    patterns = []
    for index in range(512):
        entry = (dictionary >> (36 * index)) % (1 << 36)
        length, value = entry % 16, entry >> 4
        need(1 <= length <= 8 and value < (1 << (4 * length)), "dictionary entry bounds")
        patterns.append(format(value, "0" + str(length) + "x"))

    def evaluate(expression):
        normalized = " ".join(expression.split())
        match = re.fullmatch(r"d\s+(0x[0-9a-f]+)", normalized)
        need(match is not None, "exact packed Nat expression required")
        code = literal(match[1])
        need(code > 1 and (code.bit_length() - 1) % 9 == 0, "leading one and 9-bit token encoding")
        rest, value, shift, tokens = code, 0, 0, 0
        while rest > 1:
            index, rest = rest % 512, rest >> 9
            entry = (dictionary >> (36 * index)) % (1 << 36)
            length, fragment = entry % 16, entry >> 4
            value += fragment << shift
            shift += 4 * length
            tokens += 1
        need(rest == 1 and tokens * 9 == code.bit_length() - 1, "exact sentinel and token count")
        need(tokens <= code.bit_length(), "structural decoder fuel is sufficient")
        return {"expression": normalized, "value": value, "tokens": tokens}

    encoded, encoded_tables = table_source(contents["NumericPackingTablesB3e8.lean"], evaluate)
    need(tables == encoded_tables, "table names/order/partition changed")
    need([entry["value"] for entry in encoded] == originals, "exact original Nat value mismatch")
    scalar_code = contents["NumericPackingContractsB3e8.lean"]
    scalar_pattern = (r"(?m)^theorem\s+original_(\d{3})\s*:\s*(d\s+0x[0-9a-f]+)"
                      r"\s*=\s*(0x[0-9a-f]+)\s*:=\s*by\s+rfl\s*$")
    scalar_matches = list(re.finditer(scalar_pattern, scalar_code))
    need([m[1] for m in scalar_matches] == [f"{i:03d}" for i in range(922)],
         "exact 922 original scalar theorem names")
    need(len(re.findall(r"(?m)^theorem\b", scalar_code)) == 922, "unparsed scalar theorem")
    for index, match in enumerate(scalar_matches):
        expression = evaluate(match[2])
        need(expression["expression"] == encoded[index]["expression"],
             "scalar proof/table expression mismatch: " + str(index))
        need(expression["value"] == originals[index] == literal(match[3]),
             "scalar proof/original value mismatch: " + str(index))
    scalar_audits = re.findall(r"(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$", scalar_code)
    need(scalar_audits == [f"original_{i:03d}" for i in range(922)],
         "all 922 scalar axiom reports required in the exact original namespace")

    table_code = contents["NumericPackingTableContractsB3e8.lean"]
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
        uses = [int(s) for s in re.findall(r"\bContracts\.original_(\d{3})\b", match[4])]
        need(uses == list(range(table["first"], table["first"] + table["count"])),
             "table proof omits/reorders scalar contracts: " + table["name"])
    expected_audits = [NAMESPACE + ".TableContracts." + name + "_exact" for name in TABLE_NAMES]
    printed_audits = re.findall(r"(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$", table_code)
    need(printed_audits == expected_audits, "all 24 fully-qualified table axiom audits required")
    need(sum(t["count"] for t in tables) == 922, "transitive coverage of all scalar proofs")
    need(contents["NumericPackingTablesB3e8.lean"] == make_tables(encoded, tables),
         "independently regenerated exact table source")
    need(table_code == make_table_contracts(tables), "independently regenerated exact table proofs")
    summary = {"sources": bindings, "decoder_count": 2, "dictionary_entries": 512,
               "dictionary_bits": dictionary.bit_length(), "token_width": 9,
               "max_pattern_hex_digits": max(map(len, patterns)),
               "max_encoded_tokens": max(entry["tokens"] for entry in encoded),
               "scalar_identity_count": 922, "table_identity_count": 24,
               "tables": tables, "all_original_Nat_values_equal": True,
               "private_helper": {"name": "congrArg2", "sha256": digest(CONS_CONGR.encode("utf-8"))},
               "all_scalar_indices_covered_by_table_audits": True,
               "all_scalar_axiom_reports_required": True,
               "numerical_source_contains_strings": False,
               "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None}
    return summary, encoded, originals


def make_tables(encoded, tables):
    text = ("import NumericPackingB3e8\n\n"
            "/-! The original 24 certificate tables using exact Nat dictionary expressions. -/\n\n"
            "set_option autoImplicit false\nset_option maxRecDepth 100000\n\n"
            "namespace " + NAMESPACE + ".Tables\nopen " + NAMESPACE + "\n\n")
    for table in tables:
        cells = encoded[table["first"]:table["first"] + table["count"]]
        text += "def " + table["name"] + " : List Nat := ["
        text += ",\n".join(entry["expression"] for entry in cells) + "]\n"
    return text + "\nend " + NAMESPACE + ".Tables\n"


def make_table_contracts(tables):
    text = ("import PureNumericDefault\nimport NumericPackingContractsB3e8\n"
            "import NumericPackingTablesB3e8\n\n"
            "/-! Exact identities with all original literal tables, assembled from all scalar proofs. -/\n\n"
            "set_option autoImplicit false\nset_option maxRecDepth 100000\n\n"
            "namespace " + NAMESPACE + ".TableContracts\n\n" + CONS_CONGR)
    for table in tables:
        proof = "rfl"
        for index in reversed(range(table["first"], table["first"] + table["count"])):
            proof = "(congrArg2 List.cons Contracts.original_" + f"{index:03d}" + " " + proof + ")"
        name = table["name"]
        text += ("theorem " + name + "_exact : Tables." + name +
                 " = WitegNumericInstructions." + name + " :=\n  " + proof + "\n\n")
    text += "end " + NAMESPACE + ".TableContracts\n\n"
    return text + "".join("#print axioms " + NAMESPACE + ".TableContracts." +
                          name + "_exact\n" for name in TABLE_NAMES)


def make_type_guard(encoded, originals):
    lines = ["import NumericPackingTableContractsB3e8", "",
             "/-! Exact scalar, table, and original-checker rewrite type guards. -/", "",
             "set_option autoImplicit false", "set_option maxRecDepth 100000", "",
             "namespace " + NAMESPACE + ".TypeGuard", ""]
    for index, (entry, value) in enumerate(zip(encoded, originals)):
        lines.append("example : (" + NAMESPACE + "." + entry["expression"] + " : Nat) = " + hex(value) + " :=")
        lines.append("  @" + NAMESPACE + ".Contracts.original_" + f"{index:03d}")
    for name in TABLE_NAMES:
        lines.append("example : " + NAMESPACE + ".Tables." + name +
                     " = WitegNumericInstructions." + name + " :=")
        lines.append("  @" + NAMESPACE + ".TableContracts." + name + "_exact")
    for name in TABLE_NAMES:
        lines.extend(["example (mode : WitegForest.Mode) (ws : List Nat) :",
            "    WitegNumericInstructions.verify mode ws " + NAMESPACE + ".Tables." + name + " =",
            "      WitegNumericInstructions.verify mode ws WitegNumericInstructions." + name + " :=",
            "  congrArg (WitegNumericInstructions.verify mode ws)",
            "    (@" + NAMESPACE + ".TableContracts." + name + "_exact)"])
    lines.extend(["", "end " + NAMESPACE + ".TypeGuard", ""])
    lines.extend("#print axioms " + NAMESPACE + ".TableContracts." + name + "_exact" for name in TABLE_NAMES)
    return "\n".join(lines) + "\n"


def source():
    need(MANIFEST["schema"] == "e1052-numeric-packing-exact-values-v1", "schema binding")
    need(MANIFEST["session_id"] == SESSION, "session binding")
    need(MANIFEST["repository"] == "tharunekam/math-work", "repository manifest binding")
    need(MANIFEST["branch"] == "swarm/problem-Erdos1052.erdos_1052", "branch manifest binding")
    need(MANIFEST["compile_order"] == ORDER, "compile order binding")
    need(MANIFEST["timeout_seconds"] == TIMEOUT, "actual command deadline binding")
    need(sha(PACKAGE / "check.py") == MANIFEST["driver_sha256"], "reviewed driver bytes")
    need(sha(HARNESS / MANIFEST["workflow_path"]) == MANIFEST["workflow_sha256"], "reviewed workflow bytes")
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
    guard = MODULES / "NumericPackingTypeGuardB3e8.lean"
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
        "type_guard_original_checker_rewrite_examples": 24,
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
    archive = directory / "lean-numeric-packing-b3e8.tar.zst"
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
        if module == "NumericPackingContractsB3e8":
            need(re.fullmatch(r"original_\d{3}", name) is not None, "scalar source audit alias")
            name = NAMESPACE + ".Contracts." + name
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


def module_objects(module, compile_ok, kernel_ok):
    path = RESULT / "module-objects.json"
    records = json.loads(path.read_text()) if path.exists() else {}
    records[module] = {"source": record(MODULES / (module + ".lean")),
                      "strict_compile_passed": compile_ok, "kernel_replay_passed": kernel_ok,
                      "objects": [record(p) for p in sorted(MODULES.glob(module + ".olean*"))]}
    write_json("module-objects.json", records)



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
    compile_order = ORDER + ["NumericPackingTypeGuardB3e8"]
    for module in compile_order:
        source_path = MODULES / (module + ".lean")
        expected = (binding["generated_exact_type_guard"]["sha256"] if module not in ORDER else
                    MANIFEST["sources"][source_path.name]["sha256"])
        need(sha(source_path) == expected, "module input changed: " + module)
        object_path = MODULES / (module + ".olean")
        need(not object_path.exists(), "preexisting object: " + module)
        try:
            command("compile-" + module, ["lean", "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                    "-M3500", "--json", "-o", object_path, source_path], cwd=MODULES, env=env)
        except Exception:
            module_objects(module, False, False)
            raise
        current = check_messages(module)
        need(all(not row["axioms"] for row in current), "all numeric identity audits must be axiom-free")
        audits.extend(current)
        need(object_path.is_file() and object_path.stat().st_size > 0, "missing object: " + module)
        object_before = sha(object_path)
        module_objects(module, True, False)
        command("kernel-" + module, ["leanchecker", "-v", module], cwd=MODULES, env=env)
        need((RESULT / ("kernel-" + module + ".stderr")).read_bytes() == b"", "kernel standard error")
        need("replaying " + module in
             (RESULT / ("kernel-" + module + ".stdout")).read_text().splitlines(), "kernel replay marker")
        need(sha(object_path) == object_before, "kernel replay changed object")
        module_objects(module, True, True)
        objects.extend(record(p) for p in sorted(MODULES.glob(module + ".olean*")))
    expected_names = {NAMESPACE + ".TableContracts." + name + "_exact" for name in TABLE_NAMES}
    for module in ["NumericPackingTableContractsB3e8", "NumericPackingTypeGuardB3e8"]:
        seen = [a["name"] for a in audits if a["module"] == module]
        need(len(seen) == 24 and set(seen) == expected_names, "complete 24-table axiom coverage")
    scalar_names = [a["name"] for a in audits if a["module"] == "NumericPackingContractsB3e8"]
    need(scalar_names == [NAMESPACE + ".Contracts.original_" + f"{i:03d}" for i in range(922)],
         "all 922 scalar axiom reports in exact order")
    need(len(audits) == 970, "922 scalar plus 24 table and 24 type-guard axiom reports")
    commands = json.loads((RESULT / "commands.json").read_text())
    wanted = {prefix + module for module in compile_order for prefix in ["compile-", "kernel-"]}
    finished = {row["name"] for row in commands if row["exit_code"] == 0 and not row["terminated_by_harness"]}
    need(wanted <= finished, "all twelve strict compile/kernel stages must pass")
    write_json("status.json", {
        "status": "EXACT_NUMERIC_PACKING_VALUES_VERIFIED", "session_id": SESSION,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "compiler_archive_sha256": MANIFEST["lean_archive_sha256"],
        "commands_sha256_at_acceptance": sha(RESULT / "commands.json"),
        "identity_counts": {"scalar": 922, "table": 24},
        "identities_verified_by_Lean": True,
        "strict_warning_check": True, "synchronous_elaboration": True,
        "fresh_objects": True, "independent_kernel_replay_modules": compile_order,
        "exact_type_guards": {"scalar": 922, "table": 24, "original_checker_rewrite": 24},
        "all_numeric_axiom_reports_empty": True, "compile_trust_level": 0,
        "axiom_audits": audits, "objects": objects,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    print((RESULT / "status.json").read_text(), flush=True)


def collect():
    """Transport every selected exact text file in bounded, hash-indexed chunks."""
    RESULT.mkdir(exist_ok=True)
    selected = sorted(p for p in RESULT.iterdir() if p.is_file() and not p.is_symlink()
                      and p.suffix in {".json", ".stdout", ".stderr", ".resources", ".py", ".yml", ".toml"})
    contract = MODULES / "NumericPackingTypeGuardB3e8.lean"
    if contract.is_file() and not contract.is_symlink():
        selected.append(contract)
    payload, index = {}, {}
    transport_names = {"evidence-transport.json", "evidence-chunk-index.json"}
    for path in selected:
        if path.name in transport_names:
            continue
        data = path.read_bytes()
        text = data.decode("utf-8", errors="strict")
        need(text.encode("utf-8") == data, "text evidence byte roundtrip")
        name = str(path.relative_to(RESULT))
        payload[name] = text
        index[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    checked = 0
    if "commands.json" in payload:
        for command in json.loads(payload["commands.json"]):
            for field in ["stdout", "stderr", "resources"]:
                expected = command[field]
                path = Path(expected["path"]).resolve()
                need(path.is_relative_to(RESULT) and path.is_file() and not path.is_symlink(),
                     "recorded stream outside result directory")
                name = str(path.relative_to(RESULT))
                need(name in index and index[name]["bytes"] == expected["bytes"] and
                     index[name]["sha256"] == expected["sha256"], "recorded stream bytes changed: " + name)
                checked += 1
    canonical = json.dumps(payload, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    chunk_bytes = 200000
    line_payload_limit_bytes = 1000000
    total_payload_limit_bytes = 16000000
    write_json("evidence-transport.json", {
        "schema": "e1052-numeric-packing-text-evidence-v2", "files": index,
        "file_count": len(payload), "validated_command_streams": checked,
        "indexed_payload_bytes": len(canonical.encode("ascii")),
        "indexed_payload_sha256": hashlib.sha256(canonical.encode("ascii")).hexdigest(),
        "strict_utf8_roundtrip": True, "transport": "numbered canonical JSON ASCII chunks",
        "chunk_text_limit_bytes": chunk_bytes, "line_payload_limit_bytes": line_payload_limit_bytes,
        "total_payload_limit_bytes": total_payload_limit_bytes,
        "transport_only": True, "proof_status_file": "status.json"})
    payload["evidence-transport.json"] = (RESULT / "evidence-transport.json").read_bytes().decode("utf-8")
    envelope = json.dumps(payload, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    raw = envelope.encode("ascii")
    need(len(raw) <= total_payload_limit_bytes,
         "text evidence exceeds total transport bound; full artifact retained")
    total_sha = hashlib.sha256(raw).hexdigest()
    count = (len(raw) + chunk_bytes - 1) // chunk_bytes
    emitted = []
    parts = []
    for index in range(count):
        start = index * chunk_bytes
        part = raw[start:start + chunk_bytes]
        header = {
            "schema": "e1052-numeric-packing-evidence-chunk-v1",
            "part_index": index, "part_count": count, "start_byte": start,
            "chunk_bytes": len(part), "chunk_sha256": hashlib.sha256(part).hexdigest(),
            "envelope_bytes": len(raw), "envelope_sha256": total_sha,
            "encoding": "canonical JSON ASCII"}
        parts.append(header)
        record_text = json.dumps({**header, "data": part.decode("ascii")},
                                 sort_keys=True, ensure_ascii=True, separators=(",", ":"))
        need(len(record_text.encode("ascii")) <= line_payload_limit_bytes,
             "text evidence chunk exceeds line payload bound; full artifact retained")
        emitted.append(record_text)
    chunk_index = {
        "schema": "e1052-numeric-packing-evidence-chunk-index-v1",
        "part_count": count, "parts": parts, "envelope_bytes": len(raw),
        "envelope_sha256": total_sha, "chunk_text_limit_bytes": chunk_bytes,
        "line_payload_limit_bytes": line_payload_limit_bytes,
        "total_payload_limit_bytes": total_payload_limit_bytes,
        "transport_only": True, "proof_status_file": "status.json"}
    write_json("evidence-chunk-index.json", chunk_index)
    index_text = json.dumps(chunk_index, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    need(len(index_text.encode("ascii")) <= line_payload_limit_bytes, "chunk index transport bound")
    print("H3_PACKING_EVIDENCE_INDEX_JSON=" + index_text, flush=True)
    for item in emitted:
        print("H3_PACKING_EVIDENCE_CHUNK_JSON=" + item, flush=True)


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
