"""Authenticate a failed kernel diagnostic; never grant original seed acceptance.

The independent GitHub API digest must match both ZIPs. This is an evidence audit,
not a local Lean execution. External Lean library import hashes were measured by
the exact hosted driver; those absent binaries are not rehashed on this host.
"""
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import zipfile

BASE = Path(__file__).resolve().parent
REPO = BASE.parent / "math-work"
BUNDLE = BASE / "failure-48904150511"
EXTRACT = BASE / "diagnostic1-extracted"
RESULT = EXTRACT / "_temp/result"
DEPLOY = EXTRACT / "math-work/math-work/driver/verification/a325480/session-l8f5"
OLD = BASE / "attempt3-extracted/_temp/result"
COMMIT = "03deb67082c22d1ab1963a0fc7219e6970845b48"
RUN, JOB, ARTIFACT = 48904150511, 150402569533, 16585003937
ZIP_SHA = "91572bd0fdf6e7062231d7d7d9287ddec43646d101363da8c9cc026432e5b704"
OLD_ZIP_SHA = "05d737639972f19e1138d77584df01e8b744b8c36dbd2900068a7a8214c9c406"
KERNEL = "Owner36Offset2KernelDiagnosticL8f5"
EVAL = "Owner36Offset2EvalDiagnosticL8f5"
PREFIX = "verification/a325480/session-l8f5/"
PINS = {
    "offset2-diagnosis/run_diagnostic.py": "d108e1bb951137fb6a111dbb79561470e1473b7a5344a84f58e04fa8b13024f1",
    "offset2-diagnosis/request.json": "c10ca24f41314e22a04e053a08506d4219853ab1a5f8ca79af3513fc0d5d34d9",
    "offset2-diagnosis/" + KERNEL + ".lean": "19c95bcbc714b7cc0055d41ddac2cd353c0191998fee2bf520c1c065d63e4bf5",
    "offset2-diagnosis/" + EVAL + ".lean": "72d9acf32734bb59abcaa63ee6b90b153a6849f6d5083390bc2ca98fb2118a03",
    "prepare_partial3_reuse.py": "d8c39d35eb89662e60d228c01eefcc8888a89522692064376120b8779276e772",
    "partial3-reuse.json": "5b2a6d29c18c7d2d5d83675ed7a27c5b08d9023c695174a0c2fe5a6df6df13a7",
    "prepare_partial_reuse.py": "b14d441656ff1e74e3f0f3bdbfc3af34b00f44e051e6225b8512fe9ac1dda093",
    "followon/evidence.py": "214576ba3216daa49fc396cdff3af9e81b43a845c9598b6c3f50637e1f5cec80",
    "request.json": "4f9ba930811c0401241b508cbcca1cb1f9c2c39f1e4ff5bad690410dfea0edaa",
}
RUNTIME = {
    "compiler_sha256": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker_sha256": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lake_manifest_sha256": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
    "version": "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)",
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def need(test, message):
    if not test:
        raise ValueError(message)


def sidecars(obj):
    return {p.name: sha(p) for p in sorted(obj.parent.glob(obj.name + "*")) if p.is_file()}


def main():
    archive = BASE / "a325480-offset2-run48904150511-attempt1.zip"
    need(sha(archive) == ZIP_SHA and archive.stat().st_size == 5620384, "Current ZIP identity differs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)), "Duplicate ZIP members")
        for name in names:
            path = EXTRACT / name
            need(path.resolve().is_relative_to(EXTRACT.resolve()), "Unsafe ZIP member")
            need(path.read_bytes() == z.read(name), "Extracted file differs: " + name)
    old_archive = BASE / "a325480-run48901493495-attempt1.zip"
    need(sha(old_archive) == OLD_ZIP_SHA, "Previous independently authenticated artifact differs")
    with zipfile.ZipFile(old_archive) as z:
        for name in z.namelist():
            if name.startswith("_temp/result/"):
                need((OLD.parent.parent / name).read_bytes() == z.read(name), "Original extracted evidence differs")
    artifact = read(BUNDLE / "github-artifacts.json")["artifacts"]
    need(len(artifact) == 1 and artifact[0]["id"] == ARTIFACT, "Wrong GitHub artifact")
    artifact = artifact[0]
    need(artifact["digest"] == "sha256:" + ZIP_SHA and artifact["size_in_bytes"] == 5620384,
         "Independent GitHub digest/size differs")
    need(artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == COMMIT,
         "Artifact does not belong to exact launch")
    job = read(BUNDLE / "github-jobs.json")["jobs"]
    need(len(job) == 1 and job[0]["id"] == JOB and job[0]["run_id"] == RUN,
         "Wrong GitHub job")
    job = job[0]
    need(job["status"] == "completed" and job["conclusion"] == "failure", "Job failure changed")
    steps = {s["number"]: s for s in job["steps"]}
    need(steps[10]["conclusion"] == "success" and steps[11]["conclusion"] == "failure"
         and steps[12]["conclusion"] == "success", "Actual stage outcomes differ")
    runs = read(BUNDLE / "github-commit-runs.json")["workflow_runs"]
    matching = [r for r in runs if r["id"] == RUN]
    need(len(matching) == 1 and matching[0]["status"] == "completed"
         and matching[0]["conclusion"] == "failure", "Commit/run query changed")

    for relative, wanted in PINS.items():
        need(sha(DEPLOY / relative) == wanted, "Uploaded reviewed source changed: " + relative)
        git = subprocess.check_output(["git", "-C", str(REPO), "show", COMMIT + ":" + PREFIX + relative])
        need(git == (DEPLOY / relative).read_bytes(), "Uploaded source differs from committed source")
    workflow = subprocess.check_output(["git", "-C", str(REPO), "show", COMMIT + ":.github/workflows/a325480-offset2-diagnostic-l8f5.yml"])
    need(hashlib.sha256(workflow).hexdigest() == "ff10fc2e8a77912fee1e04a76502251de5ee6e8c29d104b543e53872406fc073",
         "Committed workflow differs")
    (BUNDLE / "source-workflow.yml").write_bytes(workflow)
    summary = read(RESULT / "diagnostic-summary.json")
    need(summary["github_sha"] == COMMIT and int(summary["github_run_id"]) == RUN
         and summary["github_run_attempt"] == "1" and summary["session"] == "sess-20261211-2248-l8f5",
         "Diagnostic launch binding differs")
    need(summary["driver_sha256"] == PINS["offset2-diagnosis/run_diagnostic.py"]
         and summary["request_sha256"] == PINS["offset2-diagnosis/request.json"]
         and summary["runtime"] == RUNTIME, "Diagnostic driver/request/runtime differs")
    for flag in ("official_checked", "original_result_accepted", "seed25_accepted", "registered_H2_proved", "kernel_diagnostic_passed"):
        need(summary[flag] is False, "Diagnostic falsely accepted a proof")
    need(summary["eval_result"] is True and set(summary["records"]) == {KERNEL, EVAL}, "Unexpected diagnostic result inventory")

    cert = read(RESULT / "partial3-reuse-certificate.json")
    pins = read(DEPLOY / "partial3-reuse.json")
    seed_req = read(DEPLOY / "request.json")
    diag_req = read(DEPLOY / "offset2-diagnosis/request.json")
    need(sha(RESULT / "partial3-reuse-certificate.json") == summary["prefix_certificate_sha256"], "Prefix hash differs")
    need(cert["schema"] == "a325480-authenticated-failed-prefix-v2" and cert["prefix_authenticated"] is True
         and cert["source_run_complete"] is False and cert["source_run_conclusion"] == "failure"
         and cert["complete_seed"] is False and cert["official_checked"] is False,
         "Partial failure scope changed")
    need(cert["driver_checkout_commit"] == COMMIT and cert["request_sha256"] == PINS["request.json"]
         and cert["authenticator_sha256"] == PINS["prepare_partial3_reuse.py"]
         and cert["partial_pins_sha256"] == PINS["partial3-reuse.json"]
         and cert["fresh_runtime"] == RUNTIME and cert["origin"] == pins["origin"]
         and cert["preserved_prior_lineage"] == pins["lineage"], "Prefix lineage/source/runtime differs")
    old_summary = read(OLD / "summary.json")
    need(cert["source_summary_sha256"] == sha(OLD / "summary.json")
         and old_summary["complete"] is False and old_summary["all_groups"] is False,
         "Original source failure changed")
    expected = {x["module"]: x["sha256"] for x in seed_req["dependencies"]}
    expected["Owner36Adaptive25G00Data"] = "b2f1728c857c7c1b34ff63e95d65c755e6b06e0dc2ca7e1c7f733f007e9dfc57"
    need(len(expected) == 14 and set(expected) == set(cert["copied_modules"]) == set(cert["module_inventory"])
         == set(old_summary["records"]), "Copied prefix inventory differs")
    canonical = {r["module"] for r in seed_req["dependencies"] if r.get("canonical")}
    for module, wanted in expected.items():
        relative = module.replace(".", "/")
        source, old_source = RESULT / "build" / (relative + ".lean"), OLD / "build" / (relative + ".lean")
        obj = source.with_suffix(".olean")
        record_path = RESULT / "raw" / (module + ".json")
        record = read(record_path)
        need(sha(source) == wanted == sha(old_source), "Copied source changed")
        need(record_path.read_bytes() == (OLD / "raw" / (module + ".json")).read_bytes()
             and record == old_summary["records"][module] and record["complete"] is True
             and record["runtime"] == RUNTIME and record["source_sha256"] == wanted,
             "Copied successful native receipt changed")
        need(obj.read_bytes().startswith(b"olean") and record["objects"] == sidecars(obj)
             == sidecars(old_source.with_suffix(".olean")), "Copied object/sidecar changed")
        need(cert["module_inventory"][module] == {"source_sha256": wanted, "objects": record["objects"], "receipt_sha256": sha(record_path)},
             "Prefix inventory does not bind actual native artifacts")
        for stage in record["stages"]:
            raw = RESULT / "raw" / stage["combined_output"]
            need(stage["exit_code"] == 0 and sha(raw) == stage["combined_output_sha256"]
                 and raw.read_bytes() == (OLD / "raw" / raw.name).read_bytes(), "Copied raw compiler/kernel log changed")
        need([s["stage"] for s in record["stages"]] == (["compiler"] if module in canonical else ["compiler", "kernel"]),
             "Copied stage scope changed")
    provenance = RESULT / "provenance/failed-seed25-prefix-v2"
    need((provenance / "failed-summary.json").read_bytes() == (OLD / "summary.json").read_bytes(), "Failed origin summary changed")
    need((provenance / "prior-prefix-certificate.json").read_bytes() == (OLD / "partial-reuse-certificate.json").read_bytes(), "Old13 certificate changed")
    for p in (OLD / "provenance/failed-seed25-prefix").iterdir():
        need((provenance / "prior-prefix-lineage" / p.name).read_bytes() == p.read_bytes(), "Preserved old13 lineage changed")
    for name in ("Owner36Adaptive25G00Result.json", "Owner36Adaptive25G00Result.compiler.log"):
        need((provenance / name).read_bytes() == (OLD / "raw" / name).read_bytes(), "Excluded failure history changed")
    need(not (RESULT / "build/Owner36Adaptive25G00Result.olean").exists(), "Failed Result object copied")
    need(cert["failed_compiler_log_sha256"] == sha(provenance / "Owner36Adaptive25G00Result.compiler.log"), "Failed Result log hash differs")

    diagnostics = {}
    for module in (KERNEL, EVAL):
        source = RESULT / "build" / (module + ".lean")
        record = summary["records"][module]
        need(sha(source) == PINS["offset2-diagnosis/" + module + ".lean"] == record["source_sha256"]
             and record["runtime"] == RUNTIME and record == read(RESULT / "diagnostic-raw" / (module + ".json")),
             "Diagnostic source/native receipt changed")
        imports = re.findall(r"^import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
        need(set(record["direct_imports"]) == set(imports), "Diagnostic import inventory differs")
        for dep in imports:
            if dep in expected:
                obj = RESULT / "build" / (dep.replace(".", "/") + ".olean")
                need(record["direct_imports"][dep] == {"olean_sha256": sha(obj), "sidecars": sidecars(obj)}, "Diagnostic imports another local object")
        need(len(record["stages"]) == 1 and record["stages"][0]["stage"] == "compiler", "Diagnostic stage inventory differs")
        stage = record["stages"][0]
        need(Path(stage["argv"][0]).name == "lean" and stage["argv"][1:] == ["--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"], "Compiler command changed")
        out, err = [RESULT / "diagnostic-raw" / (module + ".compiler." + suffix) for suffix in ("stdout", "stderr")]
        need(sha(out) == stage["stdout_sha256"] and sha(err) == stage["stderr_sha256"] and err.read_bytes() == b"", "Raw diagnostic stream hash differs")
        if module == KERNEL:
            need(stage["exit_code"] == 1 and record["complete"] is False and "objects" not in record
                 and sha(out) == "12d8df47ab2ebdce81ce6e0f3c2e5e9bc27094f80254416088b4dcb50c8e171e"
                 and "error: (kernel) excessive memory consumption detected" in out.read_text()
                 and "sorryAx" in out.read_text(), "Kernel failure was changed/promoted")
        else:
            need(stage["exit_code"] == 0 and record["complete"] is True and record["computation_only"] is True
                 and out.read_bytes() == b"true\n" and record["objects"] == sidecars(source.with_suffix(".olean")),
                 "Optional computation scope/output differs")
        diagnostics[module] = {"complete": record["complete"], "exit_code": stage["exit_code"], "seconds": stage["seconds"],
                               "stdout_bytes": out.stat().st_size, "stdout_sha256": sha(out), "stderr_bytes": err.stat().st_size,
                               "source_sha256": sha(source), "argv": stage["argv"]}
    actual_sources = {str(p.relative_to(RESULT / "build"))[:-5].replace("/", ".") for p in (RESULT / "build").rglob("*.lean")}
    need(actual_sources == set(expected) | {KERNEL, EVAL}, "Unexpected staged module inventory")
    report = {
        "schema": "a325480-diagnostic-evidence-review-v1", "evidence_authenticated": True,
        "proof_accepted": False, "local_lean_execution": False, "session": "sess-20261211-2248-l8f5",
        "commit": COMMIT, "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "outcome": "Actual synchronous Lean kernel rejected original offset2 decide proof because of excessive memory consumption at -M12000; separate #eval computed true.",
        "kernel_diagnostic_passed": False, "original_result_accepted": False, "seed25_accepted": False, "registered_H2_proved": False,
        "copied_prefix_modules": sorted(expected), "canonical_compiler_only": sorted(canonical),
        "noncanonical_compiler_and_kernel_modules": sorted(set(expected) - canonical),
        "diagnostics": diagnostics, "source_sha256": PINS,
        "external_runtime_validation": "Actual exact hosted driver measured pinned Lean/compiler/checker/mathlib runtime. Imported core library sidecar hashes are retained in actual receipts; external binaries were not downloaded or rehashed locally.",
        "limitations": ["The #eval output is computation only and creates no theorem acceptance.", "The failed diagnostic's recovery sorryAx is rejected.", "No original Result, complete seed, or registered H2 was accepted."],
    }
    (BUNDLE / "audit.json").write_text(json.dumps(report, indent=2) + "\n")
    for relative in ("diagnostic-summary.json", "partial3-reuse-certificate.json"):
        shutil.copyfile(RESULT / relative, BUNDLE / relative)
    for relative in ("diagnostic-raw", "raw", "provenance"):
        shutil.copytree(RESULT / relative, BUNDLE / relative, dirs_exist_ok=True)
    shutil.copyfile(BASE.parent / "a325-partial3/diagnostic-launch-48904150511.json", BUNDLE / "launch.json")
    for module in (KERNEL, EVAL):
        shutil.copyfile(RESULT / "build" / (module + ".lean"), BUNDLE / (module + ".lean"))
    print(json.dumps({"evidence_authenticated": True, "proof_accepted": False, "prefix_modules": len(expected), "report": str(BUNDLE / "audit.json"), "diagnostics": diagnostics}, indent=2))


if __name__ == "__main__":
    main()
