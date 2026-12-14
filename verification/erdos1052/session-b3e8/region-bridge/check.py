#!/usr/bin/env python3
"""Exact regional H3 bridge gate. No row closures or complete H3 verdict."""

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
VERIFIED_PREFIX = ROOT / "verified-prefix"
UPSTREAM = ROOT / "upstream"
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
MODULES = RESULT / "modules"
SESSION = "sess-20261214-0606-b3e8"
COMPILE_ORDER = ['H3ConditionalSuffixB3e8', 'RegionBridgeB3e8', 'RegionBridgeTypeGuardB3e8']
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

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
    archive = directory / "lean-conditional-suffix-b3e8.tar.zst"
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
    need(MANIFEST["schema"] == "e1052-region-bridge-gate-v1", "gate schema")
    need(MANIFEST["session_id"] == SESSION, "session")
    need(MANIFEST["repository"] == "tharunekam/math-work" and
         os.environ.get("GITHUB_REPOSITORY") == MANIFEST["repository"], "event repository")
    need(MANIFEST["branch"] == "swarm/problem-Erdos1052.erdos_1052" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"], "event branch")
    need(PACKAGE == HARNESS / MANIFEST["package_path"], "package location")
    head = git(HARNESS, "rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "exact event commit")
    need(git(VERIFIED_PREFIX, "rev-parse", "HEAD") == MANIFEST["verified_prefix_commit"],
         "previously verified prefix commit")
    need(git(UPSTREAM, "rev-parse", "HEAD") == MANIFEST["upstream_commit"], "upstream commit")
    need(git(FORMAL, "rev-parse", "HEAD") == MANIFEST["formal_commit"], "formal-conjectures commit")
    owned = [PACKAGE / name for name in MANIFEST["package_files"]]
    owned += [PACKAGE / "gate-manifest.json", HARNESS / MANIFEST["workflow_path"]]
    for path in owned:
        need(path.is_file() and not path.is_symlink(), "regular event input")
        relative = str(path.relative_to(HARNESS))
        need(git_blob(path) == git(HARNESS, "rev-parse", "HEAD:" + relative),
             "modified checkout: " + relative)
    files = {name: bound(PACKAGE / name, binding)
             for name, binding in MANIFEST["package_files"].items()}
    need(sha(HARNESS / MANIFEST["workflow_path"]) == MANIFEST["workflow_sha256"], "workflow bytes")
    need(MANIFEST["compile_order"] == COMPILE_ORDER, "exact compile order")
    for module in COMPILE_ORDER:
        content = (PACKAGE / (module + ".lean")).read_text()
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", content),
             "proof escape: " + module)
        need(not re.search(r"(?m)^\s*(?:opaque|macro|elab|run_cmd|initialize)\b", content),
             "unreviewed extension: " + module)
        need(not re.search(r"\bOMA\.solution\b", content), "unexpected complete-solution declaration")
    prefix = VERIFIED_PREFIX / MANIFEST["verified_prefix_path"]
    prefix_record = bound(prefix, MANIFEST["package_files"]["H3ConditionalSuffixB3e8.lean"])
    need(prefix.read_bytes() == (PACKAGE / "H3ConditionalSuffixB3e8.lean").read_bytes(),
         "package prefix differs from previously verified immutable source")
    canonical = []
    for binding in MANIFEST["upstream_inputs"]:
        path = UPSTREAM / binding["path"]
        need(path.is_file() and not path.is_symlink(), "canonical source missing")
        need(git_blob(path) == binding["git_blob"], "canonical source bytes: " + binding["path"])
        canonical.append({"repository_path": binding["path"],
                          "git_blob": binding["git_blob"], **record(path)})
    catalog = json.loads((UPSTREAM / "data/catalog.json").read_text())
    need(catalog["meta"]["upstreamCommit"] == MANIFEST["formal_commit"], "catalog toolchain pin")
    canonical_parent = UPSTREAM / MANIFEST["canonical_parent_path"]
    parent_record = bound(canonical_parent, MANIFEST["canonical_parent_binding"])
    generated = RESULT / "generated"
    need(not generated.exists() and not MODULES.exists(), "fresh generated/module directories required")
    generated.mkdir()
    generated_guard = generated / "RegionBridgeTypeGuardB3e8.lean"
    generated_manifest = generated / "guard-source.json"
    command("generate-canonical-guard", [sys.executable, "-I", PACKAGE / "build_guard.py",
            "--canonical", canonical_parent, "--bridge", PACKAGE / "RegionBridgeB3e8.lean",
            "--output", generated_guard, "--manifest", generated_manifest], 120, cwd=ROOT)
    need(generated_guard.read_bytes() == (PACKAGE / generated_guard.name).read_bytes(),
         "independent canonical inline type guard bytes")
    need(generated_manifest.read_bytes() == (PACKAGE / "guard-source.json").read_bytes(),
         "independent canonical inline derivation binding")
    derived = json.loads(generated_manifest.read_text())
    need(derived["required_axiom_reports"] ==
         MANIFEST["required_axiom_reports"]["RegionBridgeTypeGuardB3e8"],
         "all five original bridge declarations and six independent guards")
    need(derived["both_bridge_inline_bodies_match"] is True and
         derived["expanded_rejection_premise"] is True,
         "complete original H3 bodies and expanded rejection premise")
    MODULES.mkdir()
    for module in COMPILE_ORDER:
        shutil.copyfile(PACKAGE / (module + ".lean"), MODULES / (module + ".lean"))
    for name in ["check.py", "gate-manifest.json", "build_guard.py", "guard-source.json"]:
        shutil.copyfile(PACKAGE / name, RESULT / name)
    shutil.copyfile(HARNESS / MANIFEST["workflow_path"], RESULT / "workflow.yml")
    shutil.copyfile(canonical_parent, RESULT / "canonical-parent.lean")
    write_json("source-binding.json", {
        "session_id": SESSION, "harness_commit": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "driver_sha256": sha(PACKAGE / "check.py"),
        "gate_manifest_sha256": sha(PACKAGE / "gate-manifest.json"),
        "workflow_sha256": sha(HARNESS / MANIFEST["workflow_path"]),
        "package_files": files, "verified_prefix": prefix_record,
        "canonical_parent": parent_record, "canonical_inputs": canonical,
        "catalog_meta": catalog["meta"], "guard_source_sha256": sha(generated_manifest),
        "verified_prefix_commit": MANIFEST["verified_prefix_commit"],
        "verified_prefix_actual_gate": MANIFEST["verified_prefix_actual_gate"],
        "upstream_commit": MANIFEST["upstream_commit"], "formal_commit": MANIFEST["formal_commit"],
        "exact_previously_verified_prefix_bytes": True,
        "original_mode_row_obligations_in_exact_prefix": 922,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    save_memory_policy()
    write_json("status.json", {"status": "REGIONAL_SOURCE_BOUND_LEAN_PENDING",
               "session_id": SESSION, "regional_bridge_compiled": False,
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
    need(len(audits) == 16, "five prefix, five bridge and six independent named reports")
    commands = json.loads((RESULT / "commands.json").read_text())
    required = {"compile-" + module for module in COMPILE_ORDER} | {"kernel-" + module for module in COMPILE_ORDER}
    successful = {row["name"] for row in commands if row["exit_code"] == 0}
    need(required <= successful, "all six strict compile/replay commands")
    write_json("status.json", {
        "status": "REGIONAL_BRIDGE_CONDITIONAL_VERIFIED", "session_id": SESSION,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "guard_source_sha256": sha(RESULT / "guard-source.json"),
        "dependency_pins_sha256": sha(RESULT / "dependency-pins.json"),
        "native_imports_sha256": sha(RESULT / "native-imports.json"),
        "memory_policy_sha256": sha(RESULT / "memory-policy.json"),
        "commands_sha256_at_acceptance": sha(RESULT / "commands.json"),
        "canonical_H3_type": MANIFEST["required_type"],
        "canonical_H3_definition_checked": True,
        "expanded_rejection_premise_checked": True, "pointwise_row_cover_checked": True,
        "both_original_inline_regional_H3_contracts_checked": True,
        "original_mode_row_obligations_in_exact_prefix": 922,
        "all_regional_row_premises_remain_explicit": True,
        "bridge_declarations_audited": 5, "independent_guard_theorems": 6,
        "strict_warning_check": True, "synchronous_elaboration": True, "single_thread": True,
        "conditional_prefix_compiled": True, "conditional_prefix_kernel_replayed": True,
        "regional_bridge_compiled": True, "regional_bridge_kernel_replayed": True,
        "type_guard_compiled": True, "type_guard_kernel_replayed": True,
        "axiom_audits": audits,
        "objects": [record(p) for p in sorted(MODULES.glob("*.olean*"))],
        "compiled_prefix_bytes": (MODULES / "H3ConditionalSuffixB3e8.lean").stat().st_size,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    print((RESULT / "status.json").read_text(), flush=True)


def collect():
    """Transport every selected exact text file in bounded, hash-indexed chunks."""
    RESULT.mkdir(exist_ok=True)
    selected = sorted(p for p in RESULT.iterdir() if p.is_file() and not p.is_symlink()
                      and p.suffix in {".json", ".stdout", ".stderr", ".resources", ".py", ".yml", ".toml", ".lean"})
    selected += sorted(p for p in MODULES.glob("*.lean")
                       if p.is_file() and not p.is_symlink())
    selected += sorted(p for p in (RESULT / "canonical-sources").glob("*.lean")
                       if p.is_file() and not p.is_symlink())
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
        "schema": "e1052-region-bridge-text-evidence-v2", "files": index,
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
            "schema": "e1052-region-bridge-evidence-chunk-v1",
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
        "schema": "e1052-region-bridge-evidence-chunk-index-v1",
        "part_count": count, "parts": parts, "envelope_bytes": len(raw),
        "envelope_sha256": total_sha, "chunk_text_limit_bytes": chunk_bytes,
        "line_payload_limit_bytes": line_payload_limit_bytes,
        "total_payload_limit_bytes": total_payload_limit_bytes,
        "transport_only": True, "proof_status_file": "status.json"}
    write_json("evidence-chunk-index.json", chunk_index)
    index_text = json.dumps(chunk_index, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    need(len(index_text.encode("ascii")) <= line_payload_limit_bytes, "chunk index transport bound")
    print("H3_REGION_BRIDGE_EVIDENCE_INDEX_JSON=" + index_text, flush=True)
    for item in emitted:
        print("H3_REGION_BRIDGE_EVIDENCE_CHUNK_JSON=" + item, flush=True)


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
