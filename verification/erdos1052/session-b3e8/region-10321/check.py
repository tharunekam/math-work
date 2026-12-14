#!/usr/bin/env python3
"""Single-file canonical w=10321 regional leaf gate. No complete H3 verdict."""

import hashlib
import json
import os
import re
import runpy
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
UPSTREAM = ROOT / "upstream"
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
MODULES = RESULT / "modules"
SESSION = "sess-20261214-0606-b3e8"
COMPILE_ORDER = ["H3Region10321B3e8", "Region10321ContractB3e8"]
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
    archive = directory / "lean-region-10321-b3e8.tar.zst"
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
    source_lines = (MODULES / (module + ".lean")).read_text().splitlines()
    audits = []
    for item in MANIFEST["audit_source_positions"][module]:
        name, i = item["name"], item["source_line"]
        need(item["source_column"] == 0 and
             source_lines[i - 1] == "#print axioms " + item["source_token"],
             "exact frozen source audit position: " + name)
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
        audits.append({"name": name, "source_line": i, "source_token": item["source_token"],
                       "axioms": sorted(axioms), "report": report})
    need(len(messages) == len(audits), "unexpected informational message: " + module)
    return audits

def bound(path, binding):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "regular pinned file required: " + str(path))
    need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"] and
         git_blob(path) == binding["git_blob"], "immutable file binding: " + str(path))
    return {"git_blob": git_blob(path), **record(path)}


def canonical_contract(original):
    binding = MANIFEST["generation_inputs"]["canonical/canonical-parent.lean"]
    need(len(original) == binding["bytes"] and
         hashlib.sha256(original).hexdigest() == binding["sha256"], "original canonical bytes")
    marker = b"def H3 : Prop := "
    need(original.count(marker) == 1, "unique original canonical declaration")
    body = original.split(marker, 1)[1].split(b"\n\n/--", 1)[0]
    need(hashlib.sha256(body).hexdigest() == MANIFEST["canonical_type_sha256"],
         "exact original canonical type")
    binder = "∀ n w z s : ℕ, ".encode("utf-8")
    need(body.startswith(binder), "four original natural binders")
    regional = binder + "w = 10321 → ".encode("utf-8") + body[len(binder):]
    need(hashlib.sha256(regional).hexdigest() == MANIFEST["regional_type_sha256"],
         "only explicit regional restriction")
    result = ("import H3Region10321B3e8\n\n/-!\n# Exact canonical contract for the w = 10321 regional leaf\n\nThis independent guard is derived from the immutable original canonical H3\nstatement. It retains every arithmetic premise and the complete conclusion,\nadds only the explicit regional restriction, and has no row-closure premise.\n-/\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\nnamespace E1052SessionB3e8.Region10321Guard\n\ntheorem exact_registered_contract :\n    ".encode("utf-8") +
              regional + " :=\n  @E1052SessionB3e8.Region10321.registered\n\nend E1052SessionB3e8.Region10321Guard\n\n#print axioms E1052SessionB3e8.Region10321Guard.exact_registered_contract\n".encode("utf-8"))
    return result, hashlib.sha256(regional).hexdigest()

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
    need(MANIFEST["schema"] == "e1052-region-10321-gate-v1", "gate schema")
    need(MANIFEST["session_id"] == SESSION, "session")
    need(MANIFEST["repository"] == "tharunekam/math-work" and
         os.environ.get("GITHUB_REPOSITORY") == MANIFEST["repository"], "event repository")
    need(MANIFEST["branch"] == "swarm/problem-Erdos1052.erdos_1052" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"], "event branch")
    need(PACKAGE == HARNESS / MANIFEST["package_path"], "package location")
    head = git(HARNESS, "rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "exact event commit")
    for repo, key in [(UPSTREAM, "upstream_commit"), (FORMAL, "formal_commit")]:
        need(git(repo, "rev-parse", "HEAD") == MANIFEST[key], "immutable checkout: " + key)
    owned = [PACKAGE / name for name in MANIFEST["package_files"]]
    owned += [PACKAGE / "gate-manifest.json", HARNESS / MANIFEST["workflow_path"]]
    for path in owned:
        need(path.is_file() and not path.is_symlink(), "regular event input")
        relative = str(path.relative_to(HARNESS))
        need(git_blob(path) == git(HARNESS, "rev-parse", "HEAD:" + relative), "modified checkout: " + relative)
    files = {name: bound(PACKAGE / name, binding) for name, binding in MANIFEST["package_files"].items()}
    need(sha(HARNESS / MANIFEST["workflow_path"]) == MANIFEST["workflow_sha256"], "workflow bytes")
    need(MANIFEST["compile_order"] == COMPILE_ORDER, "exact compile order")
    need(MANIFEST["strict_compile_flags"] == ["-j1", "-DElab.async=false", "-DwarningAsError=true"] and
         MANIFEST["compile_and_kernel_timeout_seconds"] == 1200, "unchanged execution controls")
    for module in COMPILE_ORDER:
        content = (PACKAGE / (module + ".lean")).read_text()
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", content),
             "proof escape: " + module)
        need(not re.search(r"(?m)^\s*(?:opaque|macro|elab|run_cmd|initialize)\b", content),
             "unreviewed extension: " + module)
        need(not re.search(r"\bOMA\.solution\b", content), "unexpected complete-solution declaration")
        observed = [{"source_line": i, "source_token": line.removeprefix("#print axioms "),
                     "source_column": 0}
                    for i, line in enumerate(content.splitlines(), 1)
                    if line.startswith("#print axioms ")]
        expected = [{key: row[key] for key in ["source_line", "source_token", "source_column"]}
                    for row in MANIFEST["audit_source_positions"][module]]
        need(observed == expected, "exact source audit commands and positions: " + module)
        need([row["name"] for row in MANIFEST["audit_source_positions"][module]] ==
             MANIFEST["required_axiom_reports"][module], "fully qualified audit names: " + module)
    inputs = {name: PACKAGE / "inputs" / name for name in MANIFEST["generation_inputs"]}
    need(len(inputs) == 25, "24 original component modules plus independent canonical source")
    input_records = {role: bound(path, MANIFEST["generation_inputs"][role])
                     for role, path in inputs.items()}
    canonical = []
    for binding in MANIFEST["upstream_inputs"]:
        path = UPSTREAM / binding["path"]
        need(path.is_file() and not path.is_symlink(), "canonical source missing")
        need(git_blob(path) == binding["git_blob"], "canonical source bytes: " + binding["path"])
        canonical.append({"repository_path": binding["path"], "git_blob": binding["git_blob"], **record(path)})
    original_path = inputs["canonical/canonical-parent.lean"]
    need(original_path.read_bytes() == (UPSTREAM / MANIFEST["canonical_source_path"]).read_bytes(),
         "independent canonical source is exact pinned upstream reduction")
    catalog = json.loads((UPSTREAM / "data/catalog.json").read_text())
    need(catalog["meta"]["upstreamCommit"] == MANIFEST["formal_commit"], "catalog toolchain pin")
    generated = RESULT / "generated"
    need(not generated.exists() and not MODULES.exists(), "fresh generated/module directories required")
    generated.mkdir()
    source_path = generated / "H3Region10321B3e8.lean"
    transform_manifest = generated / "source-transform.json"
    command("generate-source",
            [sys.executable, "-I", PACKAGE / "generate.py", "--inputs", PACKAGE / "inputs",
             "--out", generated], 120, cwd=ROOT)
    need(source_path.read_bytes() == (PACKAGE / source_path.name).read_bytes(), "regenerated single-file source")
    need(transform_manifest.read_bytes() == (PACKAGE / "source-transform.json").read_bytes(),
         "exact reversible component source manifest")
    transformed = json.loads(transform_manifest.read_text())
    need(transformed["all_24_component_inverses_verified"] is True and
         transformed["component_count"] == 24 and transformed["row_component_count"] == 21 and
         transformed["row_body_bytes"] == 46109, "all component inverses and accepted repaired fragment")
    expected_parts = {name: binding for name, binding in MANIFEST["generation_inputs"].items()
                      if name != "canonical/canonical-parent.lean"}
    need({part["path"]: part["source"] for part in transformed["parts"]} == expected_parts,
         "inverse pins bind every retained original component")
    need(transformed["canonical"] == MANIFEST["canonical_source"] and
         transformed["canonical_type_sha256"] == MANIFEST["canonical_type_sha256"] and
         transformed["regional_type_sha256"] == MANIFEST["regional_type_sha256"],
         "original and regional type bindings")
    need(transformed["row_closure_premises"] == 0 and transformed["full_H3_proof"] is False and
         transformed["public_root"] == MANIFEST["regional_public_root"], "exact regional scope")
    budget = MANIFEST["source_budget"]
    need(source_path.stat().st_size == budget["candidate_bytes"] == 517874 and
         transformed["source_budget"] == budget and budget["limit_bytes"] == 524288 and
         budget["headroom_bytes"] == budget["limit_bytes"] - source_path.stat().st_size == 6414,
         "exact complete-file byte budget")
    contract_path = generated / "Region10321ContractB3e8.lean"
    command("generate-independent-contract",
            [sys.executable, "-I", PACKAGE / "build_contract.py", "--original", original_path,
             "--out", contract_path], 120, cwd=ROOT)
    contract, type_hash = canonical_contract(original_path.read_bytes())
    need(contract == contract_path.read_bytes() == (PACKAGE / contract_path.name).read_bytes(),
         "independent canonical constructors and frozen event contract agree")
    MODULES.mkdir()
    for module in COMPILE_ORDER:
        shutil.copyfile(generated / (module + ".lean"), MODULES / (module + ".lean"))
    for name in ["check.py", "gate-manifest.json", "generate.py", "source-transform.json",
                 "build_contract.py", "FullRegionalDependenciesB3e8.lean", "validate_full_graph.py"]:
        shutil.copyfile(PACKAGE / name, RESULT / name)
    shutil.copyfile(HARNESS / MANIFEST["workflow_path"], RESULT / "workflow.yml")
    shutil.copyfile(contract_path, RESULT / contract_path.name)
    for role, path in inputs.items():
        copy = RESULT / "generation-inputs" / role
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, copy)
    write_json("canonical-contract-source.json", {
        "canonical_source": input_records["canonical/canonical-parent.lean"],
        "contract": record(contract_path), "regional_type_sha256": type_hash,
        "canonical_H3_type": MANIFEST["required_type"], "region": "w = 10321",
        "required_audit_names": MANIFEST["required_axiom_reports"]["Region10321ContractB3e8"],
        "two_independent_canonical_builders_agree": True, "row_closure_premises": 0,
        "source_generation_only": True, "full_H3_proof": False, "stock_verdict": None})
    write_json("source-binding.json", {
        "session_id": SESSION, "harness_commit": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "driver_sha256": sha(PACKAGE / "check.py"), "gate_manifest_sha256": sha(PACKAGE / "gate-manifest.json"),
        "workflow_sha256": sha(HARNESS / MANIFEST["workflow_path"]),
        "package_files": files, "generation_inputs": input_records, "canonical_inputs": canonical,
        "catalog_meta": catalog["meta"], "source_budget": budget,
        "source_transform_sha256": sha(transform_manifest),
        "upstream_commit": MANIFEST["upstream_commit"], "formal_commit": MANIFEST["formal_commit"],
        "source_reversal_verified": True, "all_24_component_inverses_verified": True,
        "regional_public_root": MANIFEST["regional_public_root"], "region": "w = 10321",
        "row_closure_premises": 0, "full_H3_proof": False, "stock_verdict": None})
    save_memory_policy()
    write_json("status.json", {"status": "REGION_10321_SOURCE_BOUND_LEAN_PENDING",
               "session_id": SESSION, "regional_leaf_compiled": False,
               "row_closure_premises": 0, "full_H3_proof": False, "stock_verdict": None})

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
    need(len(audits) == 40, "39 retained leaf and one independent canonical axiom report")
    commands = json.loads((RESULT / "commands.json").read_text())
    required = {"compile-" + module for module in COMPILE_ORDER} | {"kernel-" + module for module in COMPILE_ORDER}
    successful = {row["name"] for row in commands if row["exit_code"] == 0}
    need(required <= successful, "all four strict compile/replay commands")
    shutil.copyfile(RESULT / "commands.json", RESULT / "proof-commands.json")
    write_json("status.json", {
        "status": "REGION_10321_CANONICAL_LEAF_VERIFIED", "session_id": SESSION,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "source_transform_sha256": sha(RESULT / "source-transform.json"),
        "canonical_contract_source_sha256": sha(RESULT / "canonical-contract-source.json"),
        "dependency_pins_sha256": sha(RESULT / "dependency-pins.json"),
        "native_imports_sha256": sha(RESULT / "native-imports.json"),
        "memory_policy_sha256": sha(RESULT / "memory-policy.json"),
        "commands_sha256_at_acceptance": sha(RESULT / "proof-commands.json"),
        "accepted_proof_command_snapshot": "proof-commands.json",
        "canonical_H3_type": MANIFEST["required_type"],
        "regional_public_root": MANIFEST["regional_public_root"],
        "independent_guard_root": MANIFEST["independent_guard_root"],
        "original_type_sha256": MANIFEST["canonical_type_sha256"],
        "regional_type_sha256": MANIFEST["regional_type_sha256"],
        "region": "w = 10321", "row_closure_premises": 0,
        "original_mode_row_obligations": 922, "original_rows": {"ordinary": 849, "six_holes": 73},
        "concrete_closed_row": {"mode": "sixHoles", "w": 10321, "original_index": 32,
                                "search_exponent": 53, "cut": 57,
                                "segment_checks": 120, "ordered_paths": 121, "actions": 3837},
        "strict_warning_check": True, "synchronous_elaboration": True, "single_thread": True,
        "regional_leaf_compiled": True, "regional_leaf_kernel_replayed": True,
        "independent_expanded_type_guard_compiled": True, "independent_type_guard_kernel_replayed": True,
        "axiom_audits": audits, "objects": [record(p) for p in sorted(MODULES.glob("*.olean*"))],
        "compiled_leaf_bytes": (MODULES / "H3Region10321B3e8.lean").stat().st_size,
        "source_budget": MANIFEST["source_budget"], "all_24_component_inverses_verified": True,
        "only_region_10321_proved": True, "full_H3_proof": False, "stock_verdict": None,
        "graph_collection_is_separate": True, "pruning_verdict": None})
    print((RESULT / "status.json").read_text(), flush=True)

def graph():
    """Post-proof metadata only; failure never changes the mathematical status."""
    status = json.loads((RESULT / "status.json").read_text())
    need(status["status"] == "REGION_10321_CANONICAL_LEAF_VERIFIED", "actual proof pairs must pass first")
    need(sha(RESULT / "proof-commands.json") == status["commands_sha256_at_acceptance"],
         "unaltered acceptance command snapshot")
    binding = json.loads((RESULT / "source-binding.json").read_text())
    need(binding["harness_commit"] == os.environ.get("GITHUB_SHA"), "same proof event")
    for module, evidence in json.loads((RESULT / "module-objects.json").read_text()).items():
        need(module in COMPILE_ORDER and evidence["strict_compile_passed"] and evidence["kernel_replay_passed"],
             "proved module before graph collection")
        for item in [evidence["source"], *evidence["objects"]]:
            need(Path(item["path"]).stat().st_size == item["bytes"] and sha(item["path"]) == item["sha256"],
                 "unchanged accepted proof source/object")
    collector = PACKAGE / "FullRegionalDependenciesB3e8.lean"
    bound(collector, MANIFEST["package_files"][collector.name])
    binaries = json.loads((RESULT / "executables.json").read_text())
    need(Path(shutil.which("lean")).resolve() == Path(binaries["lean"]["path"]).resolve() and
         sha(binaries["lean"]["path"]) == binaries["lean"]["sha256"], "unchanged graph compiler")
    directory = RESULT / "dependencies"
    need(not directory.exists(), "fresh full graph output")
    directory.mkdir()
    output = directory / "full-regional-constant-graph.json"
    env = lean_environment()
    env["LEAN_NUM_THREADS"] = "1"
    env["E1052_FULL_REGIONAL_GRAPH_OUTPUT"] = str(output)
    command("full-regional-dependency-graph",
            ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--trust=0",
             "--json", collector], 1200, cwd=MODULES, env=env)
    need((RESULT / "full-regional-dependency-graph.stdout").read_bytes() == b"" and
         (RESULT / "full-regional-dependency-graph.stderr").read_bytes() == b"", "graph compiler diagnostics")
    data = json.loads(output.read_bytes())
    need(data["schema"] == "e1052-full-regional-constant-graph-v1" and
         data["collector_status"] == "ACTUALLY_READ_CHECKED_ENVIRONMENT" and
         data["session_id"] == SESSION and data["trust_level"] == 0, "actual bound graph environment")
    need(data["source_modules"] == COMPILE_ORDER and data["publication_roots"] ==
         [MANIFEST["regional_public_root"], MANIFEST["independent_guard_root"]], "exact graph source modules/roots")
    for field in ["all_source_module_declarations_collected", "theorem_and_opaque_values_included",
                  "recursor_rule_rhs_included", "kernel_and_source_group_edges_separate", "complete"]:
        need(data[field] is True, "full graph requirement: " + field)
    need(data["namespace_filter_applied"] is False and data["missing_constants"] == [],
         "unfiltered complete graph")
    nodes = data["nodes"]
    names = [node["name"] for node in nodes]
    need(len(names) == len(set(names)) == data["constant_count"] == len(data["collected_constants"]) and
         set(names) == set(data["collected_constants"]), "complete unique node inventory")
    known = set(names)
    for node in nodes:
        for field in ["type_dependencies", "value_dependencies", "kernel_structural_dependencies",
                      "source_mutual_group_dependencies"]:
            need(set(node[field]) <= known, "all exported graph edges remain in complete node inventory")
    for field in ["source_declarations", "collection_seeds", "publication_reachable", "retained_reachable"]:
        need(set(data[field]) <= known, "all exported graph sets bound to full nodes")
    validator = PACKAGE / "validate_full_graph.py"
    bound(validator, MANIFEST["package_files"][validator.name])
    validators = runpy.run_path(str(validator))
    verified_nodes, source_names, publication_roots, retained_roots = validators["validate"](data)
    need(set(verified_nodes) == known, "independently recomputed complete graph inventory")
    write_json("graph-status.json", {
        "status": "FULL_REGIONAL_GRAPH_COLLECTED", "session_id": SESSION,
        "proof_status_sha256": sha(RESULT / "status.json"), "collector": record(collector),
        "full_graph": record(output), "constant_count": len(nodes),
        "source_declaration_count": len(source_names),
        "independent_graph_validator": record(validator),
        "complete_closures_independently_recomputed": True,
        "publication_root_count": len(publication_roots),
        "retained_root_count": len(retained_roots), "pruning_accepted": False,
        "publication_reachable_count": len(data["publication_reachable"]),
        "all_full_graph_bytes_retained_in_artifact": True,
        "metadata_only": True, "pruning_verdict": None, "full_H3_proof": False,
        "proof_verdict_unchanged": True})
    print((RESULT / "graph-status.json").read_text(), flush=True)


def collect():
    """Transport every selected exact text file in bounded, hash-indexed chunks."""
    RESULT.mkdir(exist_ok=True)
    selected = sorted(p for p in RESULT.iterdir() if p.is_file() and not p.is_symlink()
                      and p.suffix in {".json", ".stdout", ".stderr", ".resources", ".py", ".yml", ".toml"})
    contract = RESULT / "Region10321ContractB3e8.lean"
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
        "schema": "e1052-region-10321-text-evidence-v2", "files": index,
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
            "schema": "e1052-region-10321-evidence-chunk-v1",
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
        "schema": "e1052-region-10321-evidence-chunk-index-v1",
        "part_count": count, "parts": parts, "envelope_bytes": len(raw),
        "envelope_sha256": total_sha, "chunk_text_limit_bytes": chunk_bytes,
        "line_payload_limit_bytes": line_payload_limit_bytes,
        "total_payload_limit_bytes": total_payload_limit_bytes,
        "transport_only": True, "proof_status_file": "status.json"}
    write_json("evidence-chunk-index.json", chunk_index)
    index_text = json.dumps(chunk_index, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    need(len(index_text.encode("ascii")) <= line_payload_limit_bytes, "chunk index transport bound")
    print("H3_REGION_10321_EVIDENCE_INDEX_JSON=" + index_text, flush=True)
    for item in emitted:
        print("H3_REGION_10321_EVIDENCE_CHUNK_JSON=" + item, flush=True)


if __name__ == "__main__":
    need(__debug__, "optimized Python is not permitted")
    modes = {"source": source, "install": install, "cache": cache, "prepare": prepare,
             "build": build, "check": check, "graph": graph, "collect": collect}
    need(len(sys.argv) == 2 and sys.argv[1] in modes,
         "usage: check.py source|install|cache|prepare|build|check|graph|collect")
    try:
        modes[sys.argv[1]]()
    except Exception as error:
        write_json("failure-" + sys.argv[1] + ".json",
            {"stage": sys.argv[1], "error": repr(error), "session_id": SESSION,
             "full_H3_proof": False, "stock_verdict": None,
             "graph_failure_blocks_pruning_only": sys.argv[1] == "graph"})
        raise
