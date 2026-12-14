#!/usr/bin/env python3
"""Separate corrected-pruned conditional H3 prefix gate. No complete H3 verdict."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path.cwd().resolve()
PACKAGE = Path(__file__).resolve().parent
MANIFEST = json.loads((PACKAGE / "gate-manifest.json").read_text())
HARNESS = ROOT / "harness"
ORIGINAL = ROOT / "original"
NUMERIC = ROOT / "numeric"
BASELINE = ROOT / "baseline"
UPSTREAM = ROOT / "upstream"
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
MODULES = RESULT / "modules"
SESSION = "sess-20261214-0606-b3e8"
COMPILE_ORDER = ["H3PrunedConditionalB3e8", "PrunedConditionalContractB3e8"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TABLES = ["ordinary" + str(i) for i in range(22)] + ["sixHoles0", "sixHoles1"]
COUNTS = [40] * 21 + [9, 40, 33]
CONTRACT_NAMESPACE = "E1052H3B3e8.PrunedConditionalContract"
CONTRACT_HEADER = "import H3PrunedConditionalB3e8\n\n/-!\n# Original contracts for a conditional E1052 prefix\n\nThis verification module checks the canonical conditional H3 type, the original\nrow obligations and counts, and all original literal certificate tables.\nIt supplies no concrete row closures and does not assert a complete H3 proof.\n-/\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\nnamespace E1052H3B3e8.PrunedConditionalContract\n\ntheorem exact_registered_contract :\n    _root_.WitegRejectedCover.RowsClosed →\n      _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 :=\n  @_root_.WitegRejectedCover.registered_of_rows\n\ntheorem rows_closed_definition : _root_.WitegRejectedCover.RowsClosed =\n    ((∀ w ∈ _root_.WitegRejectedCover.ordinaryRows,\n      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) ∧\n     (∀ w ∈ _root_.WitegRejectedCover.sixHoleRows,\n      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0)) := rfl\n\ntheorem original_row_counts :\n    _root_.WitegRejectedCover.ordinaryRows.length = 849 ∧\n    _root_.WitegRejectedCover.sixHoleRows.length = 73 :=\n  _root_.WitegRejectedCover.row_counts\n\n"

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_blob(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def record(path):
    path = Path(path)
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}

def write_json(name, data):
    RESULT.mkdir(exist_ok=True)
    (RESULT / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def host_memory():
    """Read-only physical-memory snapshot; no resource configuration changes."""
    raw = Path("/proc/meminfo").read_text()
    values = {}
    for line in raw.splitlines():
        key, rest = line.split(":", 1)
        if key in {"MemTotal", "MemAvailable"}:
            fields = rest.split()
            need(len(fields) == 2 and fields[1] == "kB", "unexpected /proc/meminfo units")
            values[key] = int(fields[0])
    need(set(values) == {"MemTotal", "MemAvailable"}, "host memory counters missing")
    return {"source": "/proc/meminfo", "total_kib": values["MemTotal"],
            "available_kib": values["MemAvailable"]}

def command(name, argv, seconds, cwd=FORMAL, env=None):
    """Every invoked checker/build command retains raw streams and its real exit."""
    RESULT.mkdir(exist_ok=True)
    receipts = RESULT / "commands.json"
    rows = json.loads(receipts.read_text()) if receipts.exists() else []
    need(not any(row["name"] == name for row in rows), "duplicate command stage: " + name)
    out, err, stats = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    actual = ["/usr/bin/time", "-v", "-o", str(stats), "timeout", "--kill-after=30s",
              str(seconds) + "s", *map(str, argv)]
    started = datetime.now(timezone.utc).isoformat()
    memory_start = host_memory()
    begin = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        process = subprocess.run(actual, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
    row = {"name": name, "argv": list(map(str, argv)), "executed_argv": actual,
           "cwd": str(cwd), "started_utc": started, "elapsed_seconds": time.monotonic() - begin,
           "exit_code": process.returncode, "exit_code_layer": "time/timeout wrapper",
           "timeout_seconds": seconds, "stdout": record(out), "stderr": record(err),
           "resources": record(stats), "LEAN_PATH": (env or os.environ).get("LEAN_PATH"),
           "host_memory_at_start": memory_start, "host_memory_at_end": host_memory()}
    rows.append(row)
    write_json("commands.json", rows)
    print(json.dumps(row), flush=True)
    if process.returncode:
        print(out.read_text(errors="replace")[-12000:], err.read_text(errors="replace")[-4000:], flush=True)
    need(process.returncode == 0, name + " exited " + str(process.returncode))
    return row

def install():
    directory = Path(os.environ["RUNNER_TEMP"])
    archive = directory / "lean-conditional-pruned-b3e8.tar.zst"
    command("download-compiler", ["curl", "--fail", "--location", "--retry", "3",
            "--output", archive, MANIFEST["lean_url"]], 1200, cwd=ROOT)
    need(sha(archive) == MANIFEST["lean_archive_sha256"] and archive.stat().st_size == 570405234,
         "compiler archive SHA256 and exact size")
    write_json("compiler-archive.json", {"url": MANIFEST["lean_url"], **record(archive)})
    command("extract-compiler", ["tar", "--zstd", "-xf", archive, "-C", directory], 300, cwd=ROOT)
    bin_dir = directory / ("lean-" + MANIFEST["lean_version"] + "-linux") / "bin"
    need((bin_dir / "lean").is_file() and (bin_dir / "leanchecker").is_file(), "compiler/checker installation")
    with Path(os.environ["GITHUB_PATH"]).open("a") as stream:
        stream.write(str(bin_dir) + "\n")
    archive.unlink()

def cache():
    need(git(FORMAL, "rev-parse", "HEAD") == MANIFEST["formal_commit"], "formal-conjectures commit changed")
    command("lean-version", ["lean", "--version"], 30)
    version = (RESULT / "lean-version.stdout").read_text()
    need(MANIFEST["lean_version"] in version and MANIFEST["lean_commit"] in version, "compiler identity")
    write_json("executables.json", {name: record(Path(shutil.which(name)).resolve()) for name in ["lean", "leanchecker", "lake"]})
    command("mathlib-cache", ["lake", "exe", "cache", "get"], 1800)
    need(git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") == MANIFEST["mathlib_commit"], "Mathlib pin")
    lock = json.loads((FORMAL / "lake-manifest.json").read_text())
    packages = []
    for package in lock["packages"]:
        need(package["type"] == "git", "unhandled package source type")
        repo = FORMAL / ".lake/packages" / package["name"]
        need(git(repo, "rev-parse", "HEAD") == package["rev"], "package revision: " + package["name"])
        need(git(repo, "diff", "HEAD", "--", "*.lean") == "", "modified package source: " + package["name"])
        packages.append({"name": package["name"], "commit": package["rev"]})
    need(git(FORMAL, "diff", "HEAD", "--", "*.lean", "lake-manifest.json") == "", "formal tracked source/manifest changed")
    write_json("dependency-pins.json", {"formal_commit": MANIFEST["formal_commit"],
               "mathlib_commit": MANIFEST["mathlib_commit"], "packages": packages,
               "lake_manifest": record(FORMAL / "lake-manifest.json")})

def prepare():
    dest = FORMAL / "OMAReductions"
    need(not dest.exists(), "unexpected preexisting OMAReductions sources")
    dest.mkdir()
    reductions = [row for row in MANIFEST["upstream_inputs"] if row["path"].startswith("reductions/")]
    need(len(reductions) == 9, "canonical reduction count")
    staged = []
    for row in reductions:
        source_path = UPSTREAM / row["path"]
        need(git_blob(source_path) == row["git_blob"], "canonical source changed")
        name = "R_" + re.sub(r"[^A-Za-z0-9]", "_", source_path.stem)
        output = dest / (name + ".lean")
        shutil.copyfile(source_path, output)
        staged.append({"module": "OMAReductions." + name, **record(output)})
    lakefile = FORMAL / "lakefile.toml"
    before = lakefile.read_text()
    need('name = "OMAReductions"' not in before, "unexpected library already configured")
    library = '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
    lakefile.write_text(before + library)
    (RESULT / "lakefile.original.toml").write_text(before)
    shutil.copyfile(lakefile, RESULT / "lakefile.prepared.toml")
    write_json("staged-canonical-sources.json", staged)
    canonical_dir = RESULT / "canonical-sources"
    canonical_dir.mkdir()
    for path in dest.iterdir():
        shutil.copyfile(path, canonical_dir / path.name)
    for row in MANIFEST["upstream_inputs"]:
        if row["path"].startswith("tools/"):
            shutil.copyfile(UPSTREAM / row["path"], canonical_dir / Path(row["path"]).name)

def build():
    command("canonical-build", ["lake", "build", MANIFEST["required_module"]], 2400)
    command("canonical-no-build", ["lake", "--no-build", "--no-cache", "build", MANIFEST["required_module"]], 300)
    built = FORMAL / ".lake/build/lib/lean"
    problem = built / "FormalConjectures/ErdosProblems/1052.olean"
    need(problem.is_file() and problem.stat().st_size > 0, "actual FC1052 object missing")
    objects = sorted((built / "OMAReductions").glob("*.olean"))
    need(len(objects) == 9, "canonical native object count")
    all_objects = sorted((built / "OMAReductions").glob("*.olean*"))
    all_objects += sorted(problem.parent.glob("1052.olean*"))
    write_json("native-imports.json", [record(p) for p in all_objects])
    with tarfile.open(RESULT / "native-imports.tar.gz", "w:gz") as archive:
        for path in all_objects:
            archive.add(path, arcname=str(path.relative_to(FORMAL)), recursive=False)

def lean_environment():
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    env = dict(os.environ)
    entries = [str((FORMAL / item).resolve()) for item in path.split(os.pathsep) if item]
    env["LEAN_PATH"] = os.pathsep.join([str(MODULES), *entries])
    return env

def check_messages(module):
    out = RESULT / ("compile-" + module + ".stdout")
    messages = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
    need(all(m.get("severity") == "information" for m in messages), "noninformational compiler diagnostic: " + module)
    need((RESULT / ("compile-" + module + ".stderr")).read_bytes() == b"", "compiler standard error: " + module)
    audits = []
    for i, line in enumerate((MODULES / (module + ".lean")).read_text().splitlines(), 1):
        if not line.startswith("#print axioms "):
            continue
        name = line.removeprefix("#print axioms ")
        matches = [m for m in messages if m.get("data", "").startswith("'" + name + "' ")
                   and Path(m.get("fileName", "")).name == module + ".lean"
                   and m.get("pos", {}).get("line") == i and m.get("pos", {}).get("column") == 0]
        need(len(matches) == 1, "exact-position axiom report: " + name)
        report = " ".join(matches[0]["data"].split())
        axioms = set()
        if report != "'" + name + "' does not depend on any axioms":
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            need(match, "malformed axiom report: " + name)
            axioms = {x.strip() for x in match[1].split(",") if x.strip()}
        need(axioms <= ALLOWED_AXIOMS, "forbidden axiom: " + report)
        audits.append({"name": name, "source_line": i, "axioms": sorted(axioms), "report": report})
    need(len(messages) == len(audits), "unexpected informational message: " + module)
    return audits


def bound(path, binding):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "regular pinned file required: " + str(path))
    need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"] and
         git_blob(path) == binding["git_blob"], "immutable file binding: " + str(path))
    return {"git_blob": git_blob(path), **record(path)}


def literal_contract(original):
    need(hashlib.sha256(original).hexdigest() ==
         "7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613", "literal contract prefix pin")
    text = original.decode("utf-8")
    matches = list(re.finditer(
        r"(?m)^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]", text))
    need([m[1] for m in matches] == TABLES, "exact original table order")
    result = CONTRACT_HEADER
    records = []
    for match, count in zip(matches, COUNTS):
        literals = match[2].split(",\n")
        need(len(literals) == count and all(re.fullmatch(r"0x[0-9a-f]+", x) for x in literals),
             "original literal table body: " + match[1])
        result += ("theorem " + match[1] + "_literal :\n"
                   "    _root_.WitegNumericInstructions." + match[1] +
                   " = ([" + match[2] + "] : List Nat) := by\n  decide +kernel\n\n")
        records.append({"name": match[1], "length": count,
                        "literal_body_sha256": hashlib.sha256(match[2].encode()).hexdigest()})
    result += "end " + CONTRACT_NAMESPACE + "\n\n"
    names = ["exact_registered_contract", "rows_closed_definition", "original_row_counts"]
    names += [name + "_literal" for name in TABLES]
    result += "".join("#print axioms " + CONTRACT_NAMESPACE + "." + name + "\n" for name in names)
    need(sum(x["length"] for x in records) == 922, "922 original literal entries")
    return result.encode("utf-8"), records, [CONTRACT_NAMESPACE + "." + name for name in names]


def save_memory_policy():
    write_json("memory-policy.json", {
        "mathlib_modules": COMPILE_ORDER, "mathlib_compile_options": [],
        "explicit_Lean_M_option": None, "strict_options_unchanged":
            ["-j1", "-DElab.async=false", "-DwarningAsError=true"],
        "kernel_options_unchanged": ["-v"], "compile_and_kernel_timeout_seconds": 1200,
        "source_policy_git_blob": "2c57bc3bfef0df2a385d23ef16d079e7c62974be",
        "baseline": {"run_id": 48893127142, "job_id": 150364609183,
            "evidence_commit": "9065dd28374e9b0cb7c9455c510a7a0b0852a76c",
            "commands_git_blob": "cf0918faaa405f4d14b0a8da87733f41e8bd5275",
            "compile_resources_git_blob": "37823b8f3ae83423385f33ffaad53e8e7a0241c2",
            "kernel_resources_git_blob": "bedb41714d2db0ca69e925b3d366f132b1cbdf35",
            "compile_maximum_resident_kib": 8068752,
            "kernel_maximum_resident_kib": 7072048, "explicit_Lean_M_option": None},
        "observed_failed_artificial_cap": {"run_id": 49229323219, "job_id": 151449262319,
            "tail_option": "-M3500", "tail_exit_code": 134},
        "host_memory_at_source": host_memory(),
        "scope": "Use the documented no-M policy for Mathlib imports; do not configure host resources.",
        "rss_is_not_identical_to_Lean_internal_memory_accounting": True})


def source():
    RESULT.mkdir(exist_ok=True)
    need(MANIFEST["schema"] == "e1052-conditional-pruned-gate-v1", "gate schema")
    need(MANIFEST["session_id"] == SESSION, "session")
    need(MANIFEST["repository"] == "tharunekam/math-work" and
         os.environ.get("GITHUB_REPOSITORY") == MANIFEST["repository"], "event repository")
    need(MANIFEST["branch"] == "swarm/problem-Erdos1052.erdos_1052" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"], "event branch")
    need(PACKAGE == HARNESS / MANIFEST["package_path"], "package location")
    head = git(HARNESS, "rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "exact event commit")
    for repository, key in [(ORIGINAL, "prefix_commit"), (NUMERIC, "numeric_commit"),
                            (BASELINE, "baseline_commit"), (UPSTREAM, "upstream_commit"),
                            (FORMAL, "formal_commit")]:
        need(git(repository, "rev-parse", "HEAD") == MANIFEST[key], "immutable checkout: " + key)
    owned = [PACKAGE / name for name in MANIFEST["package_files"]]
    owned += [PACKAGE / "gate-manifest.json", HARNESS / MANIFEST["workflow_path"]]
    for path in owned:
        need(path.is_file() and not path.is_symlink(), "regular event input")
        relative = str(path.relative_to(HARNESS))
        need(git_blob(path) == git(HARNESS, "rev-parse", "HEAD:" + relative), "modified checkout: " + relative)
    files = {name: bound(PACKAGE / name, binding) for name, binding in MANIFEST["package_files"].items()}
    need(sha(HARNESS / MANIFEST["workflow_path"]) == MANIFEST["workflow_sha256"], "workflow bytes")
    need(MANIFEST["compile_order"] == COMPILE_ORDER, "exact compile order")
    for module in COMPILE_ORDER:
        content = (PACKAGE / (module + ".lean")).read_text()
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", content),
             "proof escape: " + module)
        need(not re.search(r"(?m)^\s*(?:opaque|macro|elab|run_cmd|initialize)\b", content),
             "unreviewed extension: " + module)
        need(not re.search(r"\bOMA\.solution\b", content), "unexpected complete-solution declaration")
    prefix = ORIGINAL / MANIFEST["prefix_path"]
    numeric_root = NUMERIC / MANIFEST["numeric_path"]
    inputs = {"prefix": prefix, "core": numeric_root / "PureNumericDefault.lean",
              "helpers": numeric_root / "NumericSuffixB3e8.lean",
              "tables": numeric_root / "NumericSuffixTablesB3e8.lean"}
    input_records = {role: bound(path, MANIFEST["generation_inputs"][role])
                     for role, path in inputs.items()}
    baseline = {role: BASELINE / binding["path"] for role, binding in MANIFEST["baseline_inputs"].items()}
    baseline_records = {role: bound(path, MANIFEST["baseline_inputs"][role])
                        for role, path in baseline.items()}
    canonical = []
    for binding in MANIFEST["upstream_inputs"]:
        path = UPSTREAM / binding["path"]
        need(path.is_file() and not path.is_symlink(), "canonical source missing")
        need(git_blob(path) == binding["git_blob"], "canonical source bytes: " + binding["path"])
        canonical.append({"repository_path": binding["path"], "git_blob": binding["git_blob"], **record(path)})
    catalog = json.loads((UPSTREAM / "data/catalog.json").read_text())
    need(catalog["meta"]["upstreamCommit"] == MANIFEST["formal_commit"], "catalog toolchain pin")
    generated = RESULT / "generated"
    need(not generated.exists() and not MODULES.exists(), "fresh generated/module directories required")
    generated.mkdir()
    base_path = generated / "H3ConditionalSuffixB3e8.lean"
    base_manifest = generated / "base-manifest.json"
    argv = [sys.executable, "-I", baseline["generator"]]
    for role in ["prefix", "core", "helpers", "tables"]:
        argv += ["--" + role, inputs[role]]
    argv += ["--output", base_path, "--manifest", base_manifest]
    command("generate-base-source", argv, 120, cwd=ROOT)
    need(base_path.read_bytes() == baseline["prefix"].read_bytes(), "regenerated exact factored base")
    need(base_manifest.read_bytes() == baseline["manifest"].read_bytes(), "base reversible manifest")
    transformed = json.loads(base_manifest.read_text())
    need(transformed["reversibility"]["inverse"]["sha256"] ==
         MANIFEST["generation_inputs"]["prefix"]["sha256"] and
         transformed["reversibility"]["inverse_byte_identical_to_original"] is True and
         transformed["reversibility"]["every_original_byte_outside_24_table_bodies_preserved"] is True,
         "exact base inverse to the original source")
    command("node-version", ["node", "--version"], 30, cwd=ROOT)
    write_json("source-tools.json", {"node": record(Path(shutil.which("node")).resolve()),
                                    "python": record(Path(sys.executable).resolve())})
    source_path = generated / "H3PrunedConditionalB3e8.lean"
    transform_manifest = generated / "candidate-manifest.json"
    source_review = generated / "source-review.json"
    command("select-pruned-source", ["node", PACKAGE / "select_pruned.cjs",
            "--prefix", prefix, "--base", base_path, "--graph", baseline["graph"],
            "--parser", baseline["parser"], "--output", source_path,
            "--manifest", transform_manifest, "--report", source_review], 120, cwd=ROOT)
    for path in [source_path, transform_manifest, source_review]:
        need(path.read_bytes() == (PACKAGE / path.name).read_bytes(), "regenerated pruning input: " + path.name)
    pruning = json.loads(transform_manifest.read_text())
    review = json.loads(source_review.read_text())
    need(pruning["schema"] == "e1052-corrected-pruning-delta-v1" and
         pruning["removed_declarations"] == 40 and pruning["bytes_removed"] == 20408 and
         pruning["output_bytes"] == 465215 and pruning["exact_inverse_reconstruction"] is True,
         "exact reviewed pruning scope")
    need(review["full_reachability_candidate_count"] == 57 and
         review["original_filtered_candidate_count"] == 65 and
         len(review["restored_by_full_reachability"]) == 8 and
         review["no_remaining_source_references"] is True and
         review["original_24_table_bodies_unchanged"] is True and
         review["original_registered_theorem_unchanged"] is True and
         review["original_row_counts_unchanged"] is True, "full graph plus surviving-source review")
    inverse = source_path.read_bytes()
    for item in reversed(pruning["removals"]):
        data = item["removed_text"].encode("utf-8")
        need(len(data) == item["bytes"] and hashlib.sha256(data).hexdigest() == item["sha256"],
             "exact removed source bytes")
        position = item["candidate_byte_position_at_removal"]
        need(0 <= position <= len(inverse), "byte inverse position")
        inverse = inverse[:position] + data + inverse[position:]
    need(inverse == base_path.read_bytes(), "independent byte inverse of corrected pruning")
    contract, literal_tables, contract_audits = literal_contract(prefix.read_bytes())
    contract_path = generated / "PrunedConditionalContractB3e8.lean"
    contract_path.write_bytes(contract)
    need(contract == (PACKAGE / contract_path.name).read_bytes(), "independent original literal contract")
    need(contract_audits == MANIFEST["required_axiom_reports"]["PrunedConditionalContractB3e8"],
         "all 27 explicit independent contract audits")
    MODULES.mkdir()
    for module in COMPILE_ORDER:
        shutil.copyfile(generated / (module + ".lean"), MODULES / (module + ".lean"))
    for name in ["check.py", "gate-manifest.json", "select_pruned.cjs", "candidate-manifest.json", "source-review.json"]:
        shutil.copyfile(PACKAGE / name, RESULT / name)
    shutil.copyfile(HARNESS / MANIFEST["workflow_path"], RESULT / "workflow.yml")
    shutil.copyfile(prefix, RESULT / "inherited-H3Prefix0366.lean")
    shutil.copyfile(contract_path, RESULT / contract_path.name)
    shutil.copyfile(transform_manifest, RESULT / "source-transform.json")
    shutil.copyfile(base_manifest, RESULT / "base-source-transform.json")
    baseline_copy = RESULT / "baseline-inputs"
    baseline_copy.mkdir()
    for role, path in baseline.items():
        shutil.copyfile(path, baseline_copy / (role + "-" + path.name))
    numeric_copy = RESULT / "numeric-inputs"
    numeric_copy.mkdir()
    for role in ["core", "helpers", "tables"]:
        shutil.copyfile(inputs[role], numeric_copy / inputs[role].name)
    write_json("literal-contract-source.json", {
        "original_prefix": input_records["prefix"], "contract": record(contract_path),
        "tables": literal_tables, "original_literal_count": 922, "table_count": 24,
        "exact_registered_H3_type": MANIFEST["required_type"],
        "required_audit_names": contract_audits, "scope": "Exact independent pruned-prefix conditional type and original literal table targets.",
        "source_generation_only": True, "full_H3_proof": False, "stock_verdict": None})
    write_json("source-binding.json", {
        "session_id": SESSION, "harness_commit": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "driver_sha256": sha(PACKAGE / "check.py"), "gate_manifest_sha256": sha(PACKAGE / "gate-manifest.json"),
        "workflow_sha256": sha(HARNESS / MANIFEST["workflow_path"]),
        "package_files": files, "generation_inputs": input_records, "baseline_inputs": baseline_records,
        "canonical_inputs": canonical, "catalog_meta": catalog["meta"], "literal_tables": literal_tables,
        "source_transform_sha256": sha(transform_manifest),
        "base_source_transform_sha256": sha(base_manifest), "source_review_sha256": sha(source_review),
        "prefix_commit": MANIFEST["prefix_commit"], "numeric_commit": MANIFEST["numeric_commit"],
        "baseline_commit": MANIFEST["baseline_commit"], "upstream_commit": MANIFEST["upstream_commit"],
        "formal_commit": MANIFEST["formal_commit"], "base_source_reversal_verified": True,
        "pruning_byte_inverse_verified": True, "removed_declarations": 40, "pruning_saving_bytes": 20408,
        "graph_provenance": review["graph_provenance"], "original_mode_row_obligations": 922,
        "separate_source_variant_requires_own_Lean_verdict": True,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    save_memory_policy()
    write_json("status.json", {"status": "PRUNED_CONDITIONAL_SOURCE_BOUND_LEAN_PENDING",
               "session_id": SESSION, "conditional_prefix_compiled": False,
               "separate_source_variant_requires_own_Lean_verdict": True,
               "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})


def module_objects(module, compile_ok, kernel_ok):
    path = RESULT / "module-objects.json"
    records = json.loads(path.read_text()) if path.exists() else {}
    records[module] = {"source": record(MODULES / (module + ".lean")),
                      "strict_compile_passed": compile_ok, "kernel_replay_passed": kernel_ok,
                      "objects": [record(p) for p in sorted(MODULES.glob(module + ".olean*"))]}
    write_json("module-objects.json", records)


def check():
    binding = json.loads((RESULT / "source-binding.json").read_text())
    need(binding["harness_commit"] == os.environ.get("GITHUB_SHA"), "event source binding")
    need(sha(PACKAGE / "check.py") == binding["driver_sha256"] and
         sha(PACKAGE / "gate-manifest.json") == binding["gate_manifest_sha256"], "driver/manifest changed")
    binaries = json.loads((RESULT / "executables.json").read_text())
    for name in ["lean", "leanchecker", "lake"]:
        need(Path(shutil.which(name)).resolve() == Path(binaries[name]["path"]).resolve() and
             sha(binaries[name]["path"]) == binaries[name]["sha256"], "executable changed: " + name)
    env = lean_environment()
    env["LEAN_NUM_THREADS"] = "1"
    audits = []
    for module in COMPILE_ORDER:
        source_path = MODULES / (module + ".lean")
        need(sha(source_path) == MANIFEST["package_files"][source_path.name]["sha256"], "module source changed")
        object_path = MODULES / (module + ".olean")
        need(not object_path.exists(), "preexisting module object")
        try:
            command("compile-" + module, ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                    "--json", "-o", object_path, source_path], 1200, cwd=MODULES, env=env)
        except Exception:
            module_objects(module, False, False)
            raise
        current = check_messages(module)
        need([row["name"] for row in current] == MANIFEST["required_axiom_reports"][module],
             "complete exact named axiom set: " + module)
        audits.extend({"module": module, **row} for row in current)
        need(object_path.is_file() and object_path.stat().st_size > 0, "missing module object")
        before = sha(object_path)
        module_objects(module, True, False)
        command("kernel-" + module, ["leanchecker", "-v", module], 1200, cwd=MODULES, env=env)
        need((RESULT / ("kernel-" + module + ".stderr")).read_bytes() == b"", "kernel standard error")
        need("replaying " + module in (RESULT / ("kernel-" + module + ".stdout")).read_text().splitlines(),
             "kernel replay marker")
        need(sha(object_path) == before, "object changed during replay")
        module_objects(module, True, True)
    need(len(audits) == 32, "five original and 27 independent named axiom reports")
    commands = json.loads((RESULT / "commands.json").read_text())
    required = {"compile-" + module for module in COMPILE_ORDER} | {"kernel-" + module for module in COMPILE_ORDER}
    successful = {row["name"] for row in commands if row["exit_code"] == 0}
    need(required <= successful, "all four strict compile/replay commands")
    write_json("status.json", {
        "status": "PRUNED_CONDITIONAL_PREFIX_VERIFIED", "session_id": SESSION,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "source_transform_sha256": sha(RESULT / "source-transform.json"),
        "base_source_transform_sha256": sha(RESULT / "base-source-transform.json"),
        "source_review_sha256": sha(RESULT / "source-review.json"),
        "literal_contract_source_sha256": sha(RESULT / "literal-contract-source.json"),
        "dependency_pins_sha256": sha(RESULT / "dependency-pins.json"),
        "native_imports_sha256": sha(RESULT / "native-imports.json"),
        "memory_policy_sha256": sha(RESULT / "memory-policy.json"),
        "commands_sha256_at_acceptance": sha(RESULT / "commands.json"),
        "canonical_H3_type": MANIFEST["required_type"],
        "original_mode_row_obligations": 922, "original_literal_values": 922,
        "original_literal_table_equalities": 24, "exact_RowsClosed_definition_checked": True,
        "exact_registered_conditional_contract_checked": True,
        "original_rows": {"ordinary": 849, "six_holes": 73},
        "all_row_premises_remain_explicit": True, "strict_warning_check": True,
        "synchronous_elaboration": True, "single_thread": True,
        "conditional_prefix_compiled": True, "conditional_prefix_kernel_replayed": True,
        "axiom_audits": audits, "objects": [record(p) for p in sorted(MODULES.glob("*.olean*"))],
        "compiled_prefix_bytes": (MODULES / "H3PrunedConditionalB3e8.lean").stat().st_size,
        "net_original_source_saving_bytes": 32580, "pruning_saving_bytes": 20408,
        "removed_declarations": 40, "independent_pruned_variant_compile_and_replay": True,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    print((RESULT / "status.json").read_text(), flush=True)


def collect():
    """Transport every selected exact text file in bounded, hash-indexed chunks."""
    RESULT.mkdir(exist_ok=True)
    selected = sorted(p for p in RESULT.iterdir() if p.is_file() and not p.is_symlink()
                      and p.suffix in {".json", ".stdout", ".stderr", ".resources", ".py", ".cjs", ".yml", ".toml"})
    contract = RESULT / "PrunedConditionalContractB3e8.lean"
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
        "schema": "e1052-conditional-pruned-text-evidence-v2", "files": index,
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
            "schema": "e1052-conditional-pruned-evidence-chunk-v1",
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
        "schema": "e1052-conditional-pruned-evidence-chunk-index-v1",
        "part_count": count, "parts": parts, "envelope_bytes": len(raw),
        "envelope_sha256": total_sha, "chunk_text_limit_bytes": chunk_bytes,
        "line_payload_limit_bytes": line_payload_limit_bytes,
        "total_payload_limit_bytes": total_payload_limit_bytes,
        "transport_only": True, "proof_status_file": "status.json"}
    write_json("evidence-chunk-index.json", chunk_index)
    index_text = json.dumps(chunk_index, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    need(len(index_text.encode("ascii")) <= line_payload_limit_bytes, "chunk index transport bound")
    print("H3_PRUNED_CONDITIONAL_EVIDENCE_INDEX_JSON=" + index_text, flush=True)
    for item in emitted:
        print("H3_PRUNED_CONDITIONAL_EVIDENCE_CHUNK_JSON=" + item, flush=True)


if __name__ == "__main__":
    need(__debug__, "optimized Python is not permitted")
    modes = {"source": source, "install": install, "cache": cache, "prepare": prepare,
             "build": build, "check": check, "collect": collect}
    need(len(sys.argv) == 2 and sys.argv[1] in modes,
         "usage: check.py source|install|cache|prepare|build|check|collect")
    try:
        modes[sys.argv[1]]()
    except Exception as error:
        write_json("failure-" + sys.argv[1] + ".json",
            {"stage": sys.argv[1], "error": repr(error), "session_id": SESSION,
             "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
        raise
