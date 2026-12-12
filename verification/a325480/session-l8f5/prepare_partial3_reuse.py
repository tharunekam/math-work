"""Authenticate fourteen completed modules from the pinned third failed seed25 run.

This separate v2 prefix gate preserves the failed G00Result and the earlier
thirteen-module lineage. It never grants full-seed or registered-H2 acceptance.
Deploy beside the unchanged prepare_partial_reuse.py and followon/evidence.py.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
SHARED_CODE = {
    "prepare_partial_reuse.py": "b14d441656ff1e74e3f0f3bdbfc3af34b00f44e051e6225b8512fe9ac1dda093",
    "followon/evidence.py": "214576ba3216daa49fc396cdff3af9e81b43a845c9598b6c3f50637e1f5cec80",
}


def file_sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


for relative, wanted in SHARED_CODE.items():
    if file_sha(HERE / relative) != wanted:
        raise ValueError("Reviewed shared authenticator changed: " + relative)
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "followon"))
from prepare_partial_reuse import download_failed
from evidence import NAME, need, sha, write_json, runtime, sidecars, seed_manifest, copy_modules


def authenticate_prefix(extraction, pins, request, manifest, current_runtime, external_paths):
    spec = pins["origin"]
    candidates = []
    for path in extraction.rglob("summary.json"):
        value = json.loads(path.read_bytes())
        if (value.get("seed") == 25 and value.get("driver_checkout_commit") == spec["head_sha"]
                and str(value.get("github_run_id")) == str(spec["run_id"])):
            candidates.append((path, value))
    need(len(candidates) == 1, "Expected exactly one pinned third-run summary")
    summary_path, summary = candidates[0]
    result, build, raw = summary_path.parent, summary_path.parent / "build", summary_path.parent / "raw"
    need(summary["complete"] is False and summary["all_groups"] is False and summary["official_checked"] is False,
         "The third source run must remain a failed incomplete seed proof")
    need(summary["session"] == request["session"] and summary["github_sha"] == spec["head_sha"], "Wrong source session/head")
    need(int(summary["github_run_id"]) == spec["run_id"] and int(summary["github_run_attempt"]) == spec["run_attempt"], "Wrong source run/attempt")
    need(summary["driver_sha256"] == spec["driver_sha256"] and summary["request_sha256"] == spec["request_sha256"], "Wrong source driver/request")
    originals = {}
    for name, wanted in (("replay.py", spec["driver_sha256"]), ("request.json", spec["request_sha256"])):
        matches = [p for p in extraction.rglob(name) if p.is_file() and sha(p) == wanted]
        need(len(matches) == 1, "Missing or ambiguous reviewed source file: " + name)
        originals[name] = matches[0]
    need(json.loads(originals["request.json"].read_bytes()) == request, "Current proof inputs differ from the exact third-run request")
    need(summary["source_revisions"] == request["revisions"] and summary["runtime"] == current_runtime,
         "Source revisions/runtime differ from the freshly restored genuine environment")
    first = manifest["groups"][0]
    need(first["data"] == "Owner36Adaptive25G00Data" and first["result"] == "Owner36Adaptive25G00Result"
         and summary["groups"] == [0] and summary["offsets"] == first["hi"] - first["lo"]
         and summary["tree_nodes"] == first["nodes"], "Wrong original pilot coverage")
    source_pins = {row["module"]: row["sha256"] for row in request["dependencies"]}
    source_pins.update(manifest["modules"])
    need(len(source_pins) == 60 and set(summary["staged_sources"]) == set(source_pins), "Unexpected source inventory")
    for module, wanted in source_pins.items():
        need(NAME.fullmatch(module), "Unsafe source module")
        source = build / (module.replace(".", "/") + ".lean")
        need(sha(source) == wanted and summary["staged_sources"][module]["source_sha256"] == wanted, "Original source differs: " + module)
    owned = [row for row in request["dependencies"] if row.get("checkout") == "owned"]
    need(len(owned) == 1 and owned[0]["module"] == "Owner36LookupBlocks", "Unexpected owned support scope")
    repaired = (build / "Owner36LookupBlocks.lean").read_bytes()
    need(repaired.count(b"j < mid") == 1, "Owned notation repair is ambiguous")
    before = repaired.replace(b"j < mid", b"j<mid")
    need(hashlib.sha256(before).hexdigest() == owned[0]["original_source"]["sha256"], "Owned Lookup differs beyond two spaces")
    need(hashlib.sha1(b"blob " + str(len(repaired)).encode() + b"\0" + repaired).hexdigest() == owned[0]["git_blob"], "Owned Lookup Git blob differs")

    expected = {row["module"]: row["sha256"] for row in request["dependencies"]}
    expected[first["data"]] = manifest["modules"][first["data"]]
    need(len(expected) == 14 and sorted(expected) == pins["expected_complete_modules"], "Unexpected fourteen-module prefix")
    need(set(summary["records"]) == set(expected), "Source receipt contains missing or extra completed modules")
    canonical = {row["module"] for row in request["dependencies"] if row.get("canonical")}
    inventory = {}
    for module, wanted in expected.items():
        source = build / (module.replace(".", "/") + ".lean")
        obj = source.with_suffix(".olean")
        record = json.loads((raw / (module + ".json")).read_bytes())
        need(record == summary["records"][module] and record["complete"] is True and record["module"] == module
             and record["source_sha256"] == wanted and record["runtime"] == current_runtime
             and record["canonical_ancestor"] == (module in canonical), "Completed native receipt differs: " + module)
        with obj.open("rb") as stream:
            need(stream.read(5) == b"olean", "Invalid native object")
        need(record["objects"] == sidecars(obj), "Native object/sidecar inventory differs: " + module)
        imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
        need(set(record["direct_imports"]) == set(imports), "Direct import inventory differs: " + module)
        for dep in imports:
            need(dep not in source_pins or dep in expected, "Completed prefix imports an unaccepted local module")
            relative = Path(dep.replace(".", "/") + ".olean")
            locations = ([build] if dep in expected else []) + external_paths
            imported = next((root / relative for root in locations if (root / relative).is_file()), None)
            need(imported is not None, "Missing genuine native import: " + dep)
            need(record["direct_imports"][dep] == {"olean_sha256": sha(imported), "sidecars": sidecars(imported)}, "Native import identity differs: " + dep)
        compiler_args = ["--root=.", "-j1", "-M12000", "-DElab.async=false",
                         *([] if module in canonical else ["-DwarningAsError=true"]),
                         "-o", str(obj.relative_to(build)), str(source.relative_to(build))]
        stages = [("compiler", "lean", compiler_args)]
        if module not in canonical:
            stages.append(("kernel", "leanchecker", ["-v", module]))
        need(len(record["stages"]) == len(stages), "Missing compiler or independent kernel stage")
        for stage, (label, executable, arguments) in zip(record["stages"], stages):
            need(stage["stage"] == label and stage["exit_code"] == 0 and Path(stage["argv"][0]).name == executable
                 and stage["argv"][1:] == arguments, "Unexpected original command or exit: " + module)
            log = raw / (module + "." + label + ".log")
            need(stage["combined_output"] == log.name and stage["combined_output_sha256"] == sha(log), "Original raw log differs")
            text = log.read_text(errors="replace")
            need(module in canonical or "sorryAx" not in text, "Completed noncanonical source reports sorryAx")
            if label == "kernel":
                need(text.strip() == "replaying " + module, "Unexpected independent kernel output")
        inventory[module] = {"source_sha256": wanted, "objects": record["objects"], "receipt_sha256": sha(raw / (module + ".json"))}

    failed = pins["failed_module"]
    need(failed == first["result"] and failed not in expected, "Wrong excluded failed Result module")
    failure = json.loads((raw / (failed + ".json")).read_bytes())
    need(failure["module"] == failed and failure["complete"] is False and failure["source_sha256"] == source_pins[failed]
         and failure["runtime"] == current_runtime and failure["canonical_ancestor"] is False and len(failure["stages"]) == 1,
         "Original failed Result receipt differs")
    stage = failure["stages"][0]
    log = raw / (failed + ".compiler.log")
    need(stage["stage"] == "compiler" and stage["exit_code"] == 1 and Path(stage["argv"][0]).name == "lean"
         and stage["argv"][1:] == ["--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true",
                                   "-o", failed + ".olean", failed + ".lean"], "Wrong failed Result compiler command")
    need(stage["combined_output"] == log.name and stage["combined_output_sha256"] == sha(log) == pins["failed_compiler_log_sha256"], "Failed Result output differs")
    text = log.read_text()
    need(summary["failure"] == failed + " compiler failed: " + text[-2000:] and "checkBlock 25 2 3" in text
         and "did not reduce to `isTrue` or `isFalse`" in text and "sorryAx" in text,
         "Source failure does not preserve the observed offset2 diagnostic")

    lineage = pins["lineage"]
    old_certificate_path = result / "partial-reuse-certificate.json"
    need(sha(old_certificate_path) == lineage["certificate_sha256"] == summary["partial_reuse_certificate_sha256"], "Prior prefix certificate changed")
    old_certificate = json.loads(old_certificate_path.read_bytes())
    old_modules = sorted(set(expected) - {"Owner36LookupBlocks"})
    need(len(old_modules) == 13 and lineage["expected_complete_modules"] == old_modules
         and old_certificate["copied_modules"] == old_modules and set(summary["reused_modules"]) == set(old_modules), "Wrong thirteen-module reuse history")
    need(old_certificate["schema"] == "a325480-authenticated-failed-prefix-v1" and old_certificate["prefix_authenticated"] is True
         and old_certificate["source_run_complete"] is False and old_certificate["source_run_conclusion"] == "failure"
         and old_certificate["complete_seed"] is False and old_certificate["official_checked"] is False
         and old_certificate["excluded_failed_module"] == "Owner36LookupBlocks", "Prior failure was promoted or differently scoped")
    need(old_certificate["origin"] == lineage["origin"] and old_certificate["partial_pins_sha256"] == lineage["partial_pins_sha256"]
         and old_certificate["authenticator_sha256"] == SHARED_CODE["prepare_partial_reuse.py"]
         and old_certificate["driver_checkout_commit"] == spec["head_sha"] and old_certificate["request_sha256"] == spec["request_sha256"]
         and old_certificate["fresh_runtime"] == current_runtime and old_certificate["original_commands_and_logs_preserved"] is True,
         "Prior prefix source/runtime binding differs")
    need(set(old_certificate["module_inventory"]) == set(old_modules), "Prior module inventory differs")
    for module in old_modules:
        need(old_certificate["module_inventory"][module] == inventory[module], "Prior successful receipt was edited: " + module)
    old_provenance = result / "provenance/failed-seed25-prefix"
    old_summary_path = old_provenance / "failed-summary.json"
    need(sha(old_summary_path) == old_certificate["source_summary_sha256"], "Prior failed summary changed")
    old_summary = json.loads(old_summary_path.read_bytes())
    need(old_summary["complete"] is False and old_summary["official_checked"] is False
         and old_summary["github_sha"] == lineage["origin"]["head_sha"]
         and str(old_summary["github_run_id"]) == str(lineage["origin"]["run_id"])
         and set(old_summary["records"]) == set(old_modules), "Prior failed summary has wrong identity/scope")
    for module in old_modules:
        need(old_summary["records"][module] == summary["records"][module], "Native receipt differs across retained history: " + module)
    need(sha(old_provenance / "original-request.json") == lineage["origin"]["request_sha256"]
         and sha(old_provenance / "original-replay.py") == lineage["origin"]["driver_sha256"], "Prior original source files changed")
    need(sha(old_provenance / "source-workflow.yml") == lineage["origin"]["workflow_sha256"], "Prior workflow code changed")
    old_download = json.loads((old_provenance / "download.json").read_bytes())
    need(sha(old_provenance / "download.json") == lineage["download_sha256"] and old_download["pins"] == lineage["origin"]
         and old_download["archive_sha256"] == lineage["origin"]["artifact_sha256"], "Prior artifact download binding changed")
    need(old_download["run"]["status"] == "completed" and old_download["run"]["conclusion"] == "failure"
         and old_download["job"]["id"] == lineage["source_job_id"] and old_download["job"]["status"] == "completed"
         and old_download["job"]["conclusion"] == "failure", "Prior run/job failure identity changed")
    old_log = old_provenance / "Owner36LookupBlocks.compiler.log"
    need(sha(old_log) == lineage["failed_compiler_log_sha256"] == old_certificate["failed_compiler_log_sha256"], "Prior Lookup failure output changed")
    old_failure = json.loads((old_provenance / "Owner36LookupBlocks.json").read_bytes())
    need(old_failure["complete"] is False and old_failure["module"] == "Owner36LookupBlocks"
         and old_failure["source_sha256"] == owned[0]["original_source"]["sha256"] and old_failure["runtime"] == current_runtime
         and old_failure["canonical_ancestor"] is False and len(old_failure["stages"]) == 1
         and old_failure["stages"][0]["exit_code"] == 1 and old_failure["stages"][0]["combined_output_sha256"] == sha(old_log),
         "Prior failed Lookup receipt changed")
    old_stage = old_failure["stages"][0]
    need(old_stage["stage"] == "compiler" and Path(old_stage["argv"][0]).name == "lean"
         and old_stage["argv"][1:] == ["--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true",
                                       "-o", "Owner36LookupBlocks.olean", "Owner36LookupBlocks.lean"]
         and old_stage["combined_output"] == old_log.name, "Prior failing Lookup command changed")
    need(old_summary["failure"] == "Owner36LookupBlocks compiler failed: " + old_log.read_text()[-2000:]
         and "Matroid.IsStrictMinor j" in old_log.read_text(), "Prior notation failure was altered")
    return result, originals, {
        "schema": "a325480-authenticated-failed-prefix-v2", "prefix_authenticated": True,
        "source_run_complete": False, "source_run_conclusion": "failure", "complete_seed": False, "official_checked": False,
        "origin": spec, "source_summary_sha256": sha(summary_path), "copied_modules": sorted(expected), "module_inventory": inventory,
        "excluded_failed_module": failed, "failed_compiler_log_sha256": sha(log), "original_commands_and_logs_preserved": True,
        "preserved_prior_lineage": lineage, "shared_code_sha256": SHARED_CODE,
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pins", type=Path)
    cli.add_argument("request", type=Path)
    for name in ("worker", "seeds", "formal", "origin-work", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    pins, request = json.loads(args.pins.read_bytes()), json.loads(args.request.read_bytes())
    need(pins["schema"] == "a325480-failed-prefix-reuse-v2" and pins["seed"] == 25 and request["seed"] == 25, "Wrong v2 partial scope")
    need(isinstance(pins["origin"]["job_id"], int) and pins["origin"]["job_id"] > 0, "Exact source job ID is unfilled")
    need(sha(args.request) == pins["origin"]["request_sha256"], "Only the exact reviewed third-run request may reuse this prefix")
    checkout = Path(subprocess.check_output(["git", "-C", str(args.request.resolve().parent), "rev-parse", "--show-toplevel"], text=True).strip())
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    need(head == os.environ.get("GITHUB_SHA") and Path(__file__).resolve().is_relative_to(checkout), "Authenticator differs from hosted checkout")
    rt, search, _, _ = runtime(args.formal, request)
    extraction = download_failed(pins["origin"], args.origin_work.resolve())
    downloaded = json.loads((args.origin_work / "download.json").read_bytes())
    need(downloaded["job"]["id"] == pins["origin"]["job_id"], "Downloaded source job ID differs")
    manifest = seed_manifest(25, request, args.worker.resolve(), args.seeds.resolve())
    result, originals, certificate = authenticate_prefix(extraction, pins, request, manifest, rt, search)
    output = args.output.resolve()
    provenance = output / "provenance/failed-seed25-prefix-v2"
    provenance.mkdir(parents=True, exist_ok=True)
    for name in ("download.json", "source-workflow.yml"):
        shutil.copyfile(args.origin_work / name, provenance / name)
    shutil.copyfile(result / "summary.json", provenance / "failed-summary.json")
    for name, path in originals.items():
        shutil.copyfile(path, provenance / ("original-" + name))
    for name in ("Owner36Adaptive25G00Result.json", "Owner36Adaptive25G00Result.compiler.log"):
        shutil.copyfile(result / "raw" / name, provenance / name)
    shutil.copyfile(result / "partial-reuse-certificate.json", provenance / "prior-prefix-certificate.json")
    prior = provenance / "prior-prefix-lineage"
    prior.mkdir(exist_ok=True)
    for name in ("download.json", "source-workflow.yml", "failed-summary.json", "original-request.json", "original-replay.py",
                 "Owner36LookupBlocks.json", "Owner36LookupBlocks.compiler.log"):
        shutil.copyfile(result / "provenance/failed-seed25-prefix" / name, prior / name)
    copy_modules(result, output, certificate["copied_modules"])
    certificate.update(authenticator_sha256=sha(Path(__file__)), driver_checkout_commit=head, request_sha256=sha(args.request),
                       partial_pins_sha256=sha(args.pins), fresh_runtime=rt)
    write_json(output / "partial3-reuse-certificate.json", certificate)
    print("Authenticated 14 completed modules; failed G00Result excluded; original thirteen-module failure lineage retained.", flush=True)


if __name__ == "__main__":
    main()
