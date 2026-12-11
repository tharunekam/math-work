"""Authenticate only the completed dependency prefix of a specifically pinned failed seed25 run.

This is not a full-seed success gate. The original failure remains preserved,
and failed Lookup/output proofs are never copied into the reusable build.
"""
import argparse
import base64
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent / "followon"))
from evidence import REPOSITORY, NAME, api, need, sha, write_json, runtime, sidecars, seed_manifest, copy_modules

def download_failed(spec, work):
    """Read one exact artifact, its workflow revision, and its actual source job."""
    work.mkdir(parents=True, exist_ok=True)
    cache = work / "api"
    need(spec["repository"] == REPOSITORY, "Wrong artifact repository")
    for key in ("run_id", "run_attempt", "artifact_id", "artifact_size"):
        need(isinstance(spec[key], int) and spec[key] > 0, "Unfilled artifact pin: " + key)
    for key, width in (("head_sha", 40), ("artifact_sha256", 64), ("workflow_sha256", 64), ("driver_sha256", 64), ("request_sha256", 64)):
        need(isinstance(spec[key], str) and re.fullmatch("[0-9a-f]{" + str(width) + "}", spec[key]), "Unfilled immutable pin: " + key)
    need(re.fullmatch(r"\.github/workflows/[A-Za-z0-9_.-]+\.ya?ml", spec["workflow_path"]), "Invalid workflow path")
    prefix = "/repos/" + REPOSITORY
    run_path = f"{prefix}/actions/runs/{spec['run_id']}/attempts/{spec['run_attempt']}"
    run = api(run_path, cache)
    need(run["head_sha"] == spec["head_sha"] and run["run_attempt"] == spec["run_attempt"], "Wrong source run revision/attempt")
    need(run["path"].split("@")[0] == spec["workflow_path"], "Wrong source workflow")
    need(run["status"] == "completed" and run["conclusion"] == "failure", "Expected the explicitly pinned failed source run")
    jobs = api(run_path + "/jobs?per_page=100", cache)["jobs"]
    matching = [j for j in jobs if j["name"] == spec["job_name"]]
    need(len(matching) == 1 and matching[0]["status"] == "completed" and matching[0]["conclusion"] == "failure", "Expected the explicitly pinned failed source job")
    metadata = api(f"{prefix}/actions/artifacts/{spec['artifact_id']}", cache)
    need(metadata["name"] == spec["artifact_name"] and metadata["size_in_bytes"] == spec["artifact_size"], "Artifact identity or size differs")
    need(not metadata["expired"] and metadata["digest"] == "sha256:" + spec["artifact_sha256"], "Expired artifact or digest mismatch")
    need(metadata["workflow_run"]["id"] == spec["run_id"] and metadata["workflow_run"]["head_sha"] == spec["head_sha"], "Artifact belongs to a different run")
    workflow = api(f"{prefix}/contents/{spec['workflow_path']}?ref={spec['head_sha']}", cache)
    need(workflow.get("encoding") == "base64", "Workflow source is unavailable")
    workflow_bytes = base64.b64decode("".join(workflow["content"].split()), validate=True)
    need(hashlib.sha256(workflow_bytes).hexdigest() == spec["workflow_sha256"], "Source workflow code differs from the reviewed pin")
    (work / "source-workflow.yml").write_bytes(workflow_bytes)
    archive = work / "artifact.zip"
    with archive.open("wb") as output:
        subprocess.run(["gh", "api", "--hostname", "github.com", f"{prefix}/actions/artifacts/{spec['artifact_id']}/zip"], stdout=output, check=True)
    need(archive.stat().st_size == spec["artifact_size"] and sha(archive) == spec["artifact_sha256"], "Downloaded ZIP differs from its immutable pin")
    extraction = work / "extracted"
    extraction.mkdir()
    with zipfile.ZipFile(archive) as zipped:
        members = zipped.infolist()
        need(len(members) <= 20000, "Unexpected artifact member count")
        names = [m.filename for m in members]
        need(len(names) == len(set(names)), "Duplicate ZIP paths")
        for member in members:
            path = PurePosixPath(member.filename)
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename, "Unsafe ZIP path")
            need(not stat.S_ISLNK(member.external_attr >> 16), "Artifact contains a symlink")
        bad = zipped.testzip()
        need(bad is None, "Artifact CRC failure: " + str(bad))
        zipped.extractall(extraction)
    write_json(work / "download.json", {"pins": spec, "run": run, "job": matching[0], "artifact": metadata,
                                        "archive_sha256": sha(archive), "workflow_sha256": spec["workflow_sha256"]})
    return extraction


def authenticate_prefix(extraction, pins, request, manifest, current_runtime, external_paths):
    spec = pins["origin"]
    candidates = []
    for path in extraction.rglob("summary.json"):
        value = json.loads(path.read_bytes())
        if value.get("seed") == 25 and value.get("driver_checkout_commit") == spec["head_sha"]:
            candidates.append((path, value))
    need(len(candidates) == 1, "Expected exactly one original failed seed25 summary")
    summary_path, summary = candidates[0]
    result, build, raw = summary_path.parent, summary_path.parent / "build", summary_path.parent / "raw"
    need(summary["complete"] is False and summary["all_groups"] is False and summary["official_checked"] is False,
         "Partial gate must preserve the failed, incomplete source proof state")
    need(summary["session"] == request["session"] and summary["github_sha"] == spec["head_sha"], "Wrong original session/head")
    need(int(summary["github_run_id"]) == spec["run_id"] and int(summary["github_run_attempt"]) == spec["run_attempt"], "Wrong original run/attempt")
    need(summary["driver_sha256"] == spec["driver_sha256"] and summary["request_sha256"] == spec["request_sha256"], "Wrong original driver/request")
    originals = {}
    for name, wanted in (("replay.py", spec["driver_sha256"]), ("request.json", spec["request_sha256"])):
        matches = [p for p in extraction.rglob(name) if p.is_file() and sha(p) == wanted]
        need(len(matches) == 1, "Missing or ambiguous original driver/request bytes")
        originals[name] = matches[0]
    prior_request = json.loads(originals["request.json"].read_bytes())
    unchanged = copy.deepcopy(request)
    unchanged["dependencies"] = [r["original_source"] if r.get("checkout") == "owned" else r for r in unchanged["dependencies"]]
    need(unchanged == prior_request, "New request changes inputs beyond the explicit Lookup notation repair")
    need(summary["source_revisions"] == request["revisions"] and summary["runtime"] == current_runtime,
         "Original pins/runtime differ from freshly restored genuine environment")
    first = manifest["groups"][0]
    need(first["data"] == "Owner36Adaptive25G00Data" and summary["groups"] == [0]
         and summary["offsets"] == first["hi"] - first["lo"] and summary["tree_nodes"] == first["nodes"],
         "Unexpected original pilot coverage")
    old_sources = {r["module"]: r["sha256"] for r in prior_request["dependencies"]}
    old_sources.update(manifest["modules"])
    need(set(summary["staged_sources"]) == set(old_sources), "Original source inventory differs")
    for module, wanted in old_sources.items():
        need(NAME.fullmatch(module), "Unsafe source module")
        source = build / (module.replace(".", "/") + ".lean")
        need(sha(source) == wanted and summary["staged_sources"][module]["source_sha256"] == wanted,
             "Original staged source changed: " + module)
    expected = {r["module"]: r["sha256"] for r in request["dependencies"] if r["module"] != "Owner36LookupBlocks"}
    expected[first["data"]] = manifest["modules"][first["data"]]
    need(len(expected) == 13 and sorted(expected) == pins["expected_complete_modules"], "Unexpected completed prefix")
    need(set(summary["records"]) == set(expected), "Partial receipt must contain exactly the reviewed completed modules")
    canonical = {r["module"] for r in request["dependencies"] if r.get("canonical")}
    inventory = {}
    for module, source_sha in expected.items():
        source = build / (module.replace(".", "/") + ".lean")
        obj = source.with_suffix(".olean")
        row = json.loads((raw / (module + ".json")).read_bytes())
        need(row == summary["records"][module] and row["complete"] is True and row["module"] == module
             and row["source_sha256"] == source_sha and row["runtime"] == current_runtime
             and row["canonical_ancestor"] == (module in canonical), "Completed receipt identity differs: " + module)
        with obj.open("rb") as stream:
            need(stream.read(5) == b"olean", "Invalid native object")
        need(row["objects"] == sidecars(obj), "Object sidecar hashes differ: " + module)
        imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
        need(set(row["direct_imports"]) == set(imports), "Import inventory differs: " + module)
        for dep in imports:
            need(dep not in old_sources or dep in expected, "Completed prefix depends on an unaccepted local module")
            rel = Path(dep.replace(".", "/") + ".olean")
            locations = ([build] if dep in expected else []) + external_paths
            imported = next((p / rel for p in locations if (p / rel).is_file()), None)
            need(imported is not None, "Missing genuine import: " + dep)
            need(row["direct_imports"][dep] == {"olean_sha256": sha(imported), "sidecars": sidecars(imported)},
                 "Direct imported object differs: " + dep)
        command = ["--root=.", "-j1", "-M12000", "-DElab.async=false",
                   *([] if module in canonical else ["-DwarningAsError=true"]),
                   "-o", str(obj.relative_to(build)), str(source.relative_to(build))]
        stages = [("compiler", "lean", command)]
        if module not in canonical:
            stages.append(("kernel", "leanchecker", ["-v", module]))
        need(len(row["stages"]) == len(stages), "Missing original compiler/kernel stage")
        for stage, (label, executable, arguments) in zip(row["stages"], stages):
            need(stage["stage"] == label and stage["exit_code"] == 0 and Path(stage["argv"][0]).name == executable
                 and stage["argv"][1:] == arguments, "Unexpected original command or exit: " + module)
            log = raw / (module + "." + label + ".log")
            need(stage["combined_output"] == log.name and stage["combined_output_sha256"] == sha(log), "Raw log differs")
            text = log.read_text(errors="replace")
            need(module in canonical or "sorryAx" not in text, "Noncanonical module reports sorryAx")
            if label == "kernel":
                need(text.strip() == "replaying " + module, "Unexpected original kernel output")
        inventory[module] = {"source_sha256": source_sha, "objects": row["objects"], "receipt_sha256": sha(raw / (module + ".json"))}
    failed = pins["failed_module"]
    need(failed == "Owner36LookupBlocks" and failed not in expected, "Wrong excluded failed module")
    bad = json.loads((raw / (failed + ".json")).read_bytes())
    need(bad["module"] == failed and bad["complete"] is False and bad["source_sha256"] == old_sources[failed]
         and bad["runtime"] == current_runtime and bad["canonical_ancestor"] is False and len(bad["stages"]) == 1,
         "Original failure record differs")
    stage = bad["stages"][0]
    log = raw / (failed + ".compiler.log")
    need(stage["stage"] == "compiler" and stage["exit_code"] == 1
         and Path(stage["argv"][0]).name == "lean" and stage["argv"][1:] == ["--root=.", "-j1", "-M12000", "-DElab.async=false",
             "-DwarningAsError=true", "-o", failed + ".olean", failed + ".lean"], "Wrong failing compiler command")
    need(stage["combined_output"] == log.name and stage["combined_output_sha256"] == sha(log) == pins["failed_compiler_log_sha256"],
         "Original failure output differs")
    text = log.read_text()
    need(summary["failure"] == failed + " compiler failed: " + text[-2000:] and "Matroid.IsStrictMinor j" in text,
         "Original summary does not preserve the observed notation failure")
    return result, originals, {"schema": "a325480-authenticated-failed-prefix-v1", "prefix_authenticated": True,
        "source_run_complete": False, "source_run_conclusion": "failure", "complete_seed": False, "official_checked": False,
        "origin": spec, "source_summary_sha256": sha(summary_path), "copied_modules": sorted(expected), "module_inventory": inventory,
        "excluded_failed_module": failed, "failed_compiler_log_sha256": sha(log), "original_commands_and_logs_preserved": True}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pins", type=Path)
    cli.add_argument("request", type=Path)
    for name in ("worker", "seeds", "formal", "origin-work", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    pins, request = json.loads(args.pins.read_bytes()), json.loads(args.request.read_bytes())
    need(pins["schema"] == "a325480-failed-prefix-reuse-v1" and pins["seed"] == 25 and request["seed"] == 25,
         "Wrong partial-reuse request scope")
    checkout = Path(subprocess.check_output(["git", "-C", str(args.request.resolve().parent), "rev-parse", "--show-toplevel"], text=True).strip())
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    need(head == os.environ.get("GITHUB_SHA") and Path(__file__).resolve().is_relative_to(checkout), "Partial authenticator differs from hosted checkout")
    rt, search, _, _ = runtime(args.formal, request)
    extraction = download_failed(pins["origin"], args.origin_work.resolve())
    manifest = seed_manifest(25, request, args.worker.resolve(), args.seeds.resolve())
    result, originals, certificate = authenticate_prefix(extraction, pins, request, manifest, rt, search)
    output = args.output.resolve()
    provenance = output / "provenance/failed-seed25-prefix"
    provenance.mkdir(parents=True, exist_ok=True)
    for name in ("download.json", "source-workflow.yml"):
        shutil.copyfile(args.origin_work / name, provenance / name)
    shutil.copyfile(result / "summary.json", provenance / "failed-summary.json")
    for name, path in originals.items():
        shutil.copyfile(path, provenance / ("original-" + name))
    for name in ("Owner36LookupBlocks.json", "Owner36LookupBlocks.compiler.log"):
        shutil.copyfile(result / "raw" / name, provenance / name)
    copy_modules(result, output, certificate["copied_modules"])
    certificate.update(authenticator_sha256=sha(Path(__file__)), driver_checkout_commit=head,
        request_sha256=sha(args.request), partial_pins_sha256=sha(args.pins), fresh_runtime=rt)
    write_json(output / "partial-reuse-certificate.json", certificate)
    print("Authenticated 13 completed modules from a failed run: 12 common modules plus G00Data; failed Lookup excluded.", flush=True)


if __name__ == "__main__":
    main()
