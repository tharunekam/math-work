#!/usr/bin/env python3
"""Strict finite late-annular extension; preserve every accepted source byte."""
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path.cwd()
HARNESS, BASELINE, EXTENSION, FORMAL, STAGE, RESULT = [ROOT / p for p in ["harness", "baseline", "extension", "formal", "stage", "result"]]
REL = Path('verification/erdos1191/session-026b/late-annular')
WORKFLOW = '.github/workflows/e1191-late-annular-026b.yml'
EXTENSION_BASE = '8a3f885989e74f8525662f542ab9b3f9f9acdadd'
BASE = 'f1741d46df71efeb21c63c00227de8857a11f7b3'
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
GENERATED_SHA = "09c45b123949af64bccfc762c69d0b3598a15ea455f779e13ea8b8003921c8c8"
MODULES = ['EndpointTriangle', 'DyadicMass', 'EndpointScale', 'lemmas.EndpointGapInvolution3727', 'lemmas.AssignedHorizonWeightCCA8', 'lemmas.AssignedProxyWeightCCA8', 'LowAnnularWeightBridge0366', 'W96WeightInput', 'CodeEnergy', 'UniformCounts', 'AnnularUpperShell0366', 'AnnularUpperMass0366', 'ExpectedTypes', 'LateForwardWindow', 'ForwardExpectedTypes', 'lemmas.ProxyShellBudgetC022', 'lemmas.WeightedFiberCauchyC022', 'lemmas.WeightedMixedDegreeC022', 'lemmas.WeightedSidonBridgeC022', 'lemmas.AssignedHorizonMassCCA8', 'lemmas.WeightedSumsetLowerC022', 'lemmas.AssignedHorizonConcentrationCCA8', 'lemmas.WeightedSidonCollisionC022', 'lemmas.CloseScaleBudgetC022', 'lemmas.ShortGapBudgetC022', 'lemmas.SeparatedMixingC022', 'lemmas.SeparatedHorizonCountC022', 'lemmas.ProfileHorizonBridgeC022', 'LowAnnulus', 'LateAnnularCriterion', 'ExpectedTypes026b']
NEW_NAMES = {'LowAnnulus': ['LowAnnulus026b.horizon_index_mem_Ioc', 'LowAnnulus026b.occupied_subset_annular_powers', 'LowAnnulus026b.occupied_card_le_width', 'LowAnnulus026b.annular_concentration', 'LowAnnulus026b.separated_annular_concentration', 'LowAnnulus026b.force_annular_good_horizons'], 'LateAnnularCriterion': ['LateAnnularCriterion026b.restricted_to_annular_full', 'LateAnnularCriterion026b.actual_late_annular_good_horizons'], 'ExpectedTypes026b': ['ExpectedTypes026b.occupied_count', 'ExpectedTypes026b.separated_concentration', 'ExpectedTypes026b.original_endpoint_transfer', 'ExpectedTypes026b.actual_late_annular_criterion']}
NEW_IMPORTS = {'LowAnnulus': ['import lemmas.SeparatedHorizonCountC022'], 'LateAnnularCriterion': ['import LowAnnulus', 'import LateForwardWindow', 'import lemmas.ProfileHorizonBridgeC022'], 'ExpectedTypes026b': ['import LowAnnulus', 'import LateAnnularCriterion']}
EXPECTED_COUNTS = {'expected_dependency_modules': 10, 'expected_extension_dependency_modules': 13, 'expected_target_modules': 31, 'expected_generated_public_reports': 239, 'expected_original_compile_reports': 66, 'expected_setup_and_proof_command_count': 97, 'expected_independent_expanded_contracts': 10, 'expected_native_object_and_companion_count': 45}
ACCEPTED_BASELINE = {'source_commit': '6479dca267eaded461a480802720764b13179a4f', 'manifest_sha256': '522cf2af4848a40a2eb083050c28c7cf4ce8a3da1e95f200dd758634738506c4', 'run_id': 48922116306, 'job_id': 150463599225, 'run_attempt': 1, 'artifact_id': 16594357010, 'artifact_bytes': 3196701, 'artifact_sha256': '79ecf512de28fb4aadfe94e55392a93c0f24ab9776d7a5b138d3514893a96da4', 'module_count': 15, 'generated_public_reports': 112, 'original_compile_reports': 18, 'setup_and_proof_commands': 49, 'independent_expanded_contracts': 6, 'scope': 'accepted original 15-module finite late-forward gate; all source rows unchanged', 'source_transformation': 'none; append immutable legacy closure and three new modules'}
SCOPE = 'finite low-annulus occupied count and actual late-annular good-horizon criterion only'
_spec = importlib.util.spec_from_file_location("late_forward_inventory", Path(__file__).with_name("source_inventory.py"))
_inventory_module = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_inventory_module)
inventory = _inventory_module.inventory


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

EXECUTABLE_SHA256 = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "lake": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3",
}

PACKAGE_REVISIONS = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": MATHLIB,
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}

LEAN_ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"

LEAN_ARCHIVE_BYTES = 570405234

FC_MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def write(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n")

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def executable_pins():
    actual = {}
    for name, expected in EXECUTABLE_SHA256.items():
        path = shutil.which(name)
        need(path is not None, "missing executable: " + name)
        resolved = Path(path).resolve()
        actual[name] = {"path": str(resolved), "bytes": resolved.stat().st_size, "sha256": sha(resolved)}
        need(actual[name]["sha256"] == expected, "executable hash: " + name)
    return actual

def command(name, argv, seconds, env, cwd=STAGE):
    records_file = RESULT / "commands.json"
    records = json.loads(records_file.read_text()) if records_file.exists() else []
    need(not any(row["name"] == name for row in records), "duplicate command name")
    out, err, resources = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
    started_utc = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        proc = subprocess.run(executed, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
    record = {"name": name, "argv": argv, "executed_argv": executed, "cwd": str(cwd), "started_utc": started_utc, "timeout_seconds": seconds,
              "exit_code": proc.returncode, "seconds": time.monotonic() - start,
              "stdout_sha256": sha(out), "stderr_sha256": sha(err), "resources_sha256": sha(resources),
              "LEAN_PATH": env.get("LEAN_PATH")}
    records.append(record)
    write("commands.json", records)
    print(json.dumps(record), flush=True)
    if proc.returncode:
        print(out.read_text(errors="replace")[-20000:], err.read_text(errors="replace")[-4000:], flush=True)
    need(proc.returncode == 0, name + " returned " + str(proc.returncode))
    return out, err

def diagnostics(out, err):
    need(err.read_bytes() == b"", "compiler stderr")
    messages = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
    need(all(row.get("severity") == "information" for row in messages), "strict compiler diagnostic")
    return messages


def copy(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)


def module_path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def immutable(row, byte_key="candidate_bytes", sha_key="candidate_sha256"):
    candidate = HARNESS / row["candidate_path"]
    need(row["original_commit"] == BASE, "immutable source commit")
    need(candidate.stat().st_size == row[byte_key] and sha(candidate) == row[sha_key], "immutable candidate digest")
    need(git(BASELINE, "rev-parse", "HEAD:" + row["original_path"]) == row["original_blob"], "immutable Git blob")
    original = BASELINE / row["original_path"]
    committed = subprocess.check_output(["git", "-C", str(BASELINE), "show", "HEAD:" + row["original_path"]])
    need(candidate.read_bytes() == original.read_bytes() == committed, "immutable original bytes changed")
    return {**row, "checked_baseline_sha256": sha(original), "checked_baseline_bytes": len(committed)}


def extraction(inputs):
    bound = [immutable(row, "bytes", "sha256") for row in inputs]
    need(len(bound) == 2, "two original extraction inputs")
    script, original = [HARNESS / row["candidate_path"] for row in bound]
    target = RESULT / "extraction/W96WeightInput.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    for path in (script, original):
        copy(path, target.parent / path.name)
    out, err, resources = [target.parent / ("regenerate." + suffix) for suffix in ("stdout", "stderr", "resources")]
    argv = [sys.executable, "-I", str(script), str(original), str(target)]
    executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", "60s", *argv]
    started_utc = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        proc = subprocess.run(executed, cwd=ROOT, stdout=stdout, stderr=stderr)
    record = {"argv": argv, "executed_argv": executed, "cwd": str(ROOT), "started_utc": started_utc,
              "seconds": time.monotonic() - start, "exit_code": proc.returncode,
              "stdout_sha256": sha(out), "stderr_sha256": sha(err), "resources_sha256": sha(resources),
              "inputs": bound, "output_sha256": sha(target) if target.exists() else None}
    write("source-extraction.json", record)
    need(proc.returncode == 0 and err.read_bytes() == b"", "original extraction failed")
    need(out.read_text() == GENERATED_SHA + "\n" and sha(target) == GENERATED_SHA, "regenerated W96 bytes")
    return target


def source():
    RESULT.mkdir(exist_ok=True)
    need(not STAGE.exists() or not any(STAGE.iterdir()), "source staging must be empty")
    STAGE.mkdir(exist_ok=True)
    need(git(BASELINE, "rev-parse", "HEAD") == BASE, "actual original baseline commit")
    need(git(EXTENSION, "rev-parse", "HEAD") == EXTENSION_BASE, "actual legacy extension snapshot")
    harness_commit = git(HARNESS, "rev-parse", "HEAD")
    if "GITHUB_SHA" in os.environ:
        need(os.environ["GITHUB_SHA"] == harness_commit, "actual workflow source commit")
    manifest = json.loads((HARNESS / REL / "source-bindings.json").read_text())
    provenance = json.loads((HARNESS / REL / "dependency-provenance.json").read_text())
    extension = json.loads((HARNESS / REL / "extension-dependencies.json").read_text())
    need(manifest["baseline_commit"] == provenance["baseline_commit"] == BASE, "manifest baseline")
    need(manifest["extension_snapshot_commit"] == extension["snapshot_commit"] == EXTENSION_BASE,
         "legacy extension snapshot")
    need(sha(HARNESS / REL / "dependency-provenance.json") == manifest["dependency_provenance_sha256"],
         "original dependency provenance hash")
    need(sha(HARNESS / REL / "extension-dependencies.json") == manifest["extension_dependencies_sha256"],
         "legacy extension provenance hash")
    need(sha(HARNESS / REL / "source_inventory.py") == manifest["source_inventory_sha256"], "inventory source hash")
    need(sha(HARNESS / REL / "check.py") == manifest["driver_sha256"], "actual driver hash")
    need(sha(HARNESS / WORKFLOW) == sha(HARNESS / REL / "prepared-workflow.yml") == manifest["workflow_sha256"],
         "actual source-bound workflow hash")
    need(manifest["registered_H2_proved"] is False and manifest["root_proved"] is False and manifest["stock_verdict"] is None,
         "finite research scope boundary")
    need([row["module"] for row in manifest["sources"]] == MODULES, "module order")
    need([row["module"] for row in provenance["sources"]] == MODULES[:10], "original dependency order")
    need([row["module"] for row in extension["sources"]] == MODULES[15:-3], "complete legacy closure order")
    need(manifest["sources"][15:-3] == extension["sources"], "unchanged legacy closure bindings")
    accepted_path = HARNESS / REL / "accepted-source-bindings.json"
    need(sha(accepted_path) == ACCEPTED_BASELINE["manifest_sha256"], "accepted 15-module baseline manifest hash")
    accepted = json.loads(accepted_path.read_text())
    need(manifest["accepted_baseline"] == ACCEPTED_BASELINE, "accepted run and source binding")
    need(manifest["sources"][:15] == accepted["sources"] and
         [row["module"] for row in accepted["sources"]] == MODULES[:15],
         "all fifteen accepted source bindings unchanged")
    need({name: manifest["audit_names"][name] for name in MODULES[:15]} == accepted["audit_names"],
         "all accepted public audit inventories unchanged")
    need(accepted["expected_target_modules"] == 15 and
         accepted["expected_generated_public_reports"] == 112 and
         accepted["expected_original_compile_reports"] == 18 and
         accepted["expected_setup_and_proof_command_count"] == 49,
         "accepted baseline gate sizes unchanged")
    need(manifest["package_revisions"] == PACKAGE_REVISIONS and manifest["executable_sha256"] == EXECUTABLE_SHA256,
         "runtime pin inventory")
    need(manifest["formal_conjectures_commit"] == FC and manifest["mathlib_commit"] == MATHLIB and
         manifest["lean_commit"] == LEAN and manifest["lean_archive_sha256"] == LEAN_ARCHIVE_SHA256 and
         manifest["lean_archive_bytes"] == LEAN_ARCHIVE_BYTES and manifest["formal_manifest_sha256"] == FC_MANIFEST_SHA256,
         "toolchain pins")
    generated = extraction(provenance["extraction_inputs"])
    frozen = {row["module"]: row for row in provenance["sources"]}
    legacy = {row["module"]: row for row in extension["sources"]}
    copies, audit_names = [], {}
    for row in manifest["sources"]:
        name = row["module"]
        rel = module_path(name)
        need(row["stage_path"] == str(rel), "module path: " + name)
        candidate = HARNESS / row["candidate_path"]
        need(candidate.stat().st_size == row["candidate_bytes"] and sha(candidate) == row["candidate_sha256"],
             "candidate bytes: " + name)
        if name in frozen:
            need(all(row.get(key) == value for key, value in frozen[name].items()), "original dependency binding: " + name)
            if name == "W96WeightInput":
                need(row["origin"] == "deterministic_original_extraction" and candidate.read_bytes() == generated.read_bytes(),
                     "original W96 regeneration")
            else:
                need(row["origin"] == "immutable_dependency", "original source origin")
            immutable(row)
        elif name in legacy:
            need(row == legacy[name] and row["origin"] == "immutable_extension" and
                 row["original_commit"] == EXTENSION_BASE, "legacy immutable binding: " + name)
            original = EXTENSION / row["original_path"]
            need(git(EXTENSION, "rev-parse", "HEAD:" + row["original_path"]) == row["original_blob"],
                 "legacy Git blob: " + name)
            committed = subprocess.check_output(["git", "-C", str(EXTENSION), "show", "HEAD:" + row["original_path"]])
            need(candidate.read_bytes() == original.read_bytes() == committed, "legacy original bytes changed: " + name)
        else:
            need(row["origin"] == ("independent_contracts" if name in {"ExpectedTypes", "ForwardExpectedTypes", "ExpectedTypes026b"}
                 else "new_component"), "owned source origin: " + name)
        actual = inventory(candidate.read_text())
        need(actual == row["inventory"], "complete source inventory: " + name)
        internal = [line.split()[-1] for line in actual["imports"]
                    if line.split()[-1].split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}]
        need(row["internal_imports"] == internal and set(internal) <= set(audit_names),
             "complete topological import closure: " + name)
        need(row["native_module_companions_expected"] == candidate.read_bytes().startswith(b"module\n"),
             "module-object format binding")
        names = [declaration["name"] for declaration in actual["public_declarations"]]
        if name in NEW_NAMES:
            need(names == NEW_NAMES[name], "new exact public names: " + name)
            need(actual["imports"] == NEW_IMPORTS[name] and actual["original_prints"] == [],
                 "new exact source commands: " + name)
            committed_blob = git(HARNESS, "rev-parse", "HEAD:" + row["candidate_path"])
            need(committed_blob == row["candidate_git_blob"], "new source Git binding: " + name)
        audit_names[name] = names
        copy(candidate, STAGE / rel)
        copy(candidate, RESULT / "sources" / rel)
        audit_name = "Audit_" + name.replace(".", "_")
        audit = "import " + name + "\n\n" + "\n".join("#print axioms " + n for n in names) + "\n"
        (STAGE / (audit_name + ".lean")).write_text(audit)
        copy(STAGE / (audit_name + ".lean"), RESULT / "audits" / (audit_name + ".lean"))
        copies.append({**row, "public_names": names, "original_prints": actual["original_prints"],
                       "audit_name": audit_name, "audit_source_sha256": sha(STAGE / (audit_name + ".lean")),
                       "baseline_signature_comparison": "identical immutable bytes"
                           if row["origin"] in {"immutable_dependency", "immutable_extension"} else None})
    need(audit_names == manifest["audit_names"], "complete named audit inventory")
    need(all(manifest[key] == value for key, value in EXPECTED_COUNTS.items()), "exact gate dimensions")
    need(len(copies) == EXPECTED_COUNTS["expected_target_modules"], "all original and appended modules")
    need(sum(map(len, audit_names.values())) == EXPECTED_COUNTS["expected_generated_public_reports"],
         "all generated named axiom reports")
    need(sum(len(row["original_prints"]) for row in copies) == EXPECTED_COUNTS["expected_original_compile_reports"],
         "all original source axiom reports")
    need(sum(len(audit_names[n]) for n in ["ExpectedTypes", "ForwardExpectedTypes", "ExpectedTypes026b"]) ==
         EXPECTED_COUNTS["expected_independent_expanded_contracts"], "all original and new literal contracts")
    need(sum(3 if row["native_module_companions_expected"] else 1 for row in copies) ==
         EXPECTED_COUNTS["expected_native_object_and_companion_count"], "all required native object modes")
    for name in ["source-bindings.json", "accepted-source-bindings.json", "dependency-provenance.json",
                 "extension-dependencies.json", "source_inventory.py", "check.py", "prepared-workflow.yml"]:
        copy(HARNESS / REL / name, RESULT / name)
    write("source-authentication.json", {
        "session_id": "sess-20261214-0607-026b", "harness_commit": harness_commit,
        "baseline_commit": BASE, "extension_snapshot_commit": EXTENSION_BASE,
        "accepted_baseline": ACCEPTED_BASELINE, "sources": copies,
        "driver_sha256": sha(HARNESS / REL / "check.py"),
        "manifest_sha256": sha(HARNESS / REL / "source-bindings.json"), "audit_names": audit_names,
        "inventory_sha256": sha(HARNESS / REL / "source_inventory.py"),
        "workflow_sha256": sha(HARNESS / WORKFLOW),
        "canonical_snapshot": manifest["canonical_snapshot"], "scope": SCOPE,
        "registered_H2_proved": False, "root_proved": False, "stock_verdict": None})


def axiom_reports(messages, filename, declarations):
    need(len(messages) == len(declarations), "unexpected informational output: " + filename)
    reports = []
    for target in declarations:
        full, line = target["name"], target["line"]
        matching = [m for m in messages if m.get("severity") == "information" and
                    m.get("data", "").startswith("'" + full + "' ") and
                    tuple(Path(m.get("fileName", "")).parts[-len(Path(filename).parts):]) == tuple(Path(filename).parts) and
                    m.get("pos", {}).get("line") == line and
                    m.get("pos", {}).get("column") == target["column"]]
        need(len(matching) == 1, "named axiom report: " + full)
        text = " ".join(matching[0]["data"].split())
        if text == "'" + full + "' does not depend on any axioms":
            used = []
        else:
            match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", text)
            need(match is not None, "unrecognized axiom report: " + text)
            used = [v.strip() for v in match[1].split(",") if v.strip()]
            need(set(used) <= ALLOWED, "forbidden axioms: " + text)
        reports.append({"name": full, "axioms": used, "report": text, "line": line, "column": target["column"]})
    return reports

def setup():
    """Hosted-only setup; download, extraction and build commands retain raw streams."""
    need("GITHUB_ACTIONS" in os.environ and "GITHUB_PATH" in os.environ, "setup requires hosted workflow")
    need(git(FORMAL, "rev-parse", "HEAD") == FC, "Formal Conjectures setup pin")
    need(sha(FORMAL / "lake-manifest.json") == FC_MANIFEST_SHA256, "package manifest setup hash")
    runtime = Path(os.environ["RUNNER_TEMP"]) / "e1191-late-annular-026b-runtime"
    runtime.mkdir()
    archive = runtime / "lean-4.33.1-linux.tar.zst"
    env = dict(os.environ)
    command("runtime-download", ["curl", "--fail", "--location", "--retry", "3", "--output", str(archive),
            "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"], 1200, env, ROOT)
    need(archive.stat().st_size == LEAN_ARCHIVE_BYTES and sha(archive) == LEAN_ARCHIVE_SHA256,
         "Lean release archive authentication")
    write("runtime-archive.json", {"bytes": archive.stat().st_size, "sha256": sha(archive)})
    command("runtime-extract", ["tar", "--zstd", "-xf", str(archive), "-C", str(runtime)], 300, env, ROOT)
    archive.unlink()
    bindir = runtime / "lean-4.33.1-linux/bin"
    os.environ["PATH"] = str(bindir) + os.pathsep + os.environ["PATH"]
    env["PATH"] = os.environ["PATH"]
    write("runtime-executables.json", executable_pins())
    out, err = command("runtime-version", ["lean", "--version"], 60, env, ROOT)
    need(LEAN in out.read_text() and "4.33.1" in out.read_text() and err.read_bytes() == b"", "compiler setup version")
    command("mathlib-cache", ["lake", "exe", "cache", "get"], 2400, env, FORMAL)
    need(git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB, "Mathlib setup pin")
    with Path(os.environ["GITHUB_PATH"]).open("a") as stream:
        stream.write(str(bindir) + "\n")

def check():
    binding = json.loads((RESULT / "source-authentication.json").read_text())
    need(sha(HARNESS / REL / "check.py") == binding["driver_sha256"], "driver changed")
    need(sha(HARNESS / REL / "source-bindings.json") == binding["manifest_sha256"], "manifest changed")
    need(sha(HARNESS / REL / "source_inventory.py") == binding["inventory_sha256"], "inventory changed")
    need(binding["accepted_baseline"] == ACCEPTED_BASELINE and
         sha(HARNESS / REL / "accepted-source-bindings.json") == ACCEPTED_BASELINE["manifest_sha256"],
         "accepted baseline binding changed")
    need([row["module"] for row in binding["sources"]] == MODULES, "bound module order")
    need(git(FORMAL, "rev-parse", "HEAD") == FC, "Formal Conjectures pin")
    need(sha(FORMAL / "lake-manifest.json") == FC_MANIFEST_SHA256, "pinned package manifest hash")
    executables = executable_pins()
    committed_manifest = subprocess.check_output(["git", "-C", str(FORMAL), "show", "HEAD:lake-manifest.json"])
    need((FORMAL / "lake-manifest.json").read_bytes() == committed_manifest, "committed package manifest changed")
    packages = json.loads(committed_manifest)["packages"]
    need({p["name"]: p["rev"] for p in packages} == PACKAGE_REVISIONS and len(packages) == 9,
         "all nine package revisions")
    shutil.copyfile(FORMAL / "lake-manifest.json", RESULT / "lake-manifest.json")
    shutil.copyfile(FORMAL / "lean-toolchain", RESULT / "lean-toolchain")
    actual_packages = {}
    for package in packages:
        repo = FORMAL / ".lake/packages" / package["name"]
        actual_packages[package["name"]] = git(repo, "rev-parse", "HEAD")
        need(actual_packages[package["name"]] == package["rev"], "package revision: " + package["name"])
        subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lake-manifest.json"], check=True)
    need(actual_packages == PACKAGE_REVISIONS, "all nine checked package revisions")
    subprocess.run(["git", "-C", str(FORMAL), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lakefile.toml"], check=True)
    version = subprocess.check_output(["lean", "--version"], text=True)
    need(LEAN in version and "4.33.1" in version, "compiler version")
    raw_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    absolute_path = [str((FORMAL / part).resolve()) if not Path(part).is_absolute() else part
                     for part in raw_path.split(os.pathsep) if part]
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([*absolute_path, str(STAGE)])
    env["LEAN_NUM_THREADS"] = "1"
    write("runtime-pins.json", {"formal_conjectures": FC, "mathlib": MATHLIB, "lean_version": version.strip(),
          "executables": executables, "executable_sha256": EXECUTABLE_SHA256,
          "lake_manifest_sha256": sha(FORMAL / "lake-manifest.json"), "packages": actual_packages})

    results = []
    write("module-results.json", {"status": "IN_PROGRESS", "modules": results, "stock_verdict": None, "registered_H2_proved": False})
    for row in binding["sources"]:
        name = row["module"]
        rel = module_path(name)
        slug = name.replace(".", "_")
        obj = rel.with_suffix(".olean")
        for source_path in [STAGE / rel, RESULT / "sources" / rel, HARNESS / row["candidate_path"]]:
            need(sha(source_path) == row["candidate_sha256"], "source changed: " + str(source_path))
        need(inventory((STAGE / rel).read_text()) == row["inventory"], "bound source inventory changed")
        need(not (STAGE / obj).exists(), "preexisting candidate object")
        audit_name = row["audit_name"]
        need(sha(STAGE / (audit_name + ".lean")) == row["audit_source_sha256"], "audit source changed")
        out, err = command(slug + "-compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              "-o", str(obj), str(rel)], 1200, env)
        messages = diagnostics(out, err)
        compile_axioms = axiom_reports(messages, str(rel), row["original_prints"])
        out, err = command(slug + "-axioms", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              audit_name + ".lean"], 300, env)
        messages = diagnostics(out, err)
        audit_lines = (STAGE / (audit_name + ".lean")).read_text().splitlines()
        targets = [{"name": full, "line": audit_lines.index("#print axioms " + full) + 1, "column": 0}
                   for full in binding["audit_names"][name]]
        axioms = axiom_reports(messages, audit_name + ".lean", targets)
        out, err = command(slug + "-kernel", ["leanchecker", "-v", name], 1200, env)
        need(err.read_bytes() == b"", "kernel stderr: " + name)
        need("replaying " + name in out.read_text().splitlines(), "kernel replay marker: " + name)
        objects = []
        for path in sorted((STAGE / obj.parent).glob(obj.name + "*")):
            archive_path = Path("objects") / path.relative_to(STAGE)
            copy(path, RESULT / archive_path)
            objects.append({"path": str(archive_path), "bytes": path.stat().st_size, "sha256": sha(path)})
        expected_objects = {str(Path("objects") / obj)}
        if row["native_module_companions_expected"]:
            expected_objects |= {str(Path("objects") / obj) + suffix for suffix in [".private", ".server"]}
        need({entry["path"] for entry in objects} == expected_objects, "exact native object and companion inventory")
        results.append({"module": name, "status": "ACCEPTED_RESEARCH", "source_sha256": row["candidate_sha256"],
                        "objects": objects, "axioms": axioms, "original_compile_axioms": compile_axioms, "warnings": 0,
                        "strict_warning_check": True, "synchronous_elaboration": True, "independent_kernel": True})
        write("module-results.json", {"status": "IN_PROGRESS", "modules": results, "stock_verdict": None, "registered_H2_proved": False})
    expected_commands = ["runtime-download", "runtime-extract", "runtime-version", "mathlib-cache"]
    expected_commands += [name.replace(".", "_") + suffix for name in MODULES for suffix in ["-compile", "-axioms", "-kernel"]]
    commands = json.loads((RESULT / "commands.json").read_text())
    need(len(commands) == EXPECTED_COUNTS["expected_setup_and_proof_command_count"] and [row["name"] for row in commands] == expected_commands and
         all(row["exit_code"] == 0 for row in commands), "all actual setup/proof commands")
    write("module-results.json", {"session_id": "sess-20261214-0607-026b", "status": "ACCEPTED_RESEARCH",
          "modules": results, "source_authentication_sha256": sha(RESULT / "source-authentication.json"),
          "runtime_pins_sha256": sha(RESULT / "runtime-pins.json"), "stock_verdict": None,
          "registered_H2_proved": False, "root_proved": False, "scope": SCOPE,
          "successful_setup_and_proof_commands": len(commands),
          "independent_kernel_scope": "each of 31 actual target modules; not a replay of the full Mathlib import closure"})
    print((RESULT / "module-results.json").read_text(), flush=True)


def artifact_manifest():
    if RESULT.exists():
        # Preserve actual objects even if a later audit/parser/kernel gate fails.
        # Presence in the archive is not an acceptance classification.
        if STAGE.exists():
            for path in sorted(STAGE.rglob("*.olean*")):
                if path.is_file():
                    copy(path, RESULT / "objects" / path.relative_to(STAGE))
        entries = [{"path": str(p.relative_to(RESULT)), "bytes": p.stat().st_size, "sha256": sha(p)}
                   for p in sorted(RESULT.rglob("*")) if p.is_file() and p.name != "artifact-manifest.json"]
        write("artifact-manifest.json", {"files": entries})

if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    try:
        mode = sys.argv[1] if len(sys.argv) == 2 else ""
        need(mode in {"source", "setup", "check", "manifest"}, "usage: check.py source|setup|check|manifest")
        {"source": source, "setup": setup, "check": check, "manifest": artifact_manifest}[mode]()
    except Exception as error:
        if RESULT.exists():
            write("failure.json", {"mode": mode, "exception": type(error).__name__, "message": str(error)})
        raise
    finally:
        artifact_manifest()
