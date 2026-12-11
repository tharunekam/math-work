#!/usr/bin/env python3
"""Verify the new conditional composition after the prior182 component passes."""
import argparse
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("component_verifier", HERE / "verify.py")
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)

parser = argparse.ArgumentParser(description=__doc__)
for arg in ["repo", "component-work", "component-results", "results", "sdk"]:
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
repo = args.repo.resolve()
work = args.component_work.resolve()
component_results = args.component_results.resolve()
results = args.results.resolve()
sdk = args.sdk.resolve()
assert not results.exists(), "preserve existing verification attempts"
component_receipt = component_results / "receipt.json"
component = json.loads(component_receipt.read_text())
prepared = json.loads((component_results / "prepared.json").read_text())
config = json.loads((HERE / "config.json").read_text())
assert component["status"] == "PASS" and component["prior182_component_proved"]
assert component["independent_literal_contract_fresh_replay"] == "PASS"
assert prepared["work"] == str(work) and prepared["repo"] == str(repo)
assert component["config_sha256"] == helper.file_hash(HERE / "config.json")
assert component["driver_sha256"] == helper.file_hash(HERE / "verify.py")
assert prepared["staged_sources"] == helper.validate_sources(config, work)
base = Path(prepared["base"]) if prepared["base"] else None
assert prepared["reused_base_bindings"] == helper.validate_base(config, repo, base)
materialized_objects = []
for row in component["modules"]:
    obj = work / (row["module"].replace(".", "/") + ".olean")
    assert helper.file_hash(obj) == row["object_sha256"]
    if row["module"].startswith("lemmas.E107SemanticAssembly3823.Complement"):
        # Lean resolves a package directory in one import root. Put the three
        # exact checked objects beside their unchanged owned source modules,
        # so this package and the six semantic modules share the same root.
        target = repo / (row["module"].replace(".", "/") + ".olean")
        assert helper.file_hash(target.with_suffix(".lean")) == row["source_sha256"]
        if target.exists():
            assert helper.file_hash(target) == row["object_sha256"]
        else:
            shutil.copyfile(obj, target)
        materialized_objects.append({"module": row["module"], "path": str(target),
                                     "sha256": helper.file_hash(target)})
semantic_path = repo / "verification/e107-reduced-9538/session-3823/semantic/semantic-complete.json"
semantic = json.loads(semantic_path.read_text())
assert semantic["semantic_module_count"] == 6
for row in semantic["modules"]:
    source = repo / row["source"]
    assert helper.file_hash(source) == row["source_sha256"]
    assert helper.file_hash(source.with_suffix(".olean")) == row["object_sha256"]
    receipt = repo / row["successful_receipt"]
    assert helper.file_hash(receipt) == row["receipt_sha256"]
    assert json.loads(receipt.read_text())["status"] == "passed"
toolchain = helper.check_sdk(config, sdk)
module = "lemmas.E107SemanticAssembly3823.CompleteFromRemaining"
source = repo / (module.replace(".", "/") + ".lean")
plan = json.loads((HERE / "source-plan.json").read_text())
planned = next(x for x in plan["new_sources"] if x["path"] == str(source.relative_to(repo)))
assert helper.file_hash(source) == planned["sha256"]
env = os.environ.copy()
assert env.get("OMA_NO_LOCAL_CHECKS", "0") == "0" and not env.get("LEAN_SYSROOT")
env["PATH"] = str(sdk / "bin") + os.pathsep + env.get("PATH", "")
env["LEAN_PATH"] = os.pathsep.join(map(str, [repo, work] + ([base] if base else []) + [sdk / "lib/lean"]))
env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, [repo, work] + ([base] if base else [])))
results.mkdir(parents=True)
record = {
    "session_id": config["session_id"], "status": "running", "module": module,
    "scope": "conditional assembly; exact remaining808 semantic premise remains explicit",
    "all990_unconditionally_proved": False, "official_stock_checker_run": False,
    "source_sha256": helper.file_hash(source), "source": str(source),
    "driver_sha256": helper.file_hash(Path(__file__)),
    "component_receipt_sha256": helper.file_hash(component_receipt),
    "semantic_index_sha256": helper.file_hash(semantic_path),
    "config_sha256": helper.file_hash(HERE / "config.json"),
    "source_plan_sha256": helper.file_hash(HERE / "source-plan.json"),
    "toolchain": toolchain, "lean_path": env["LEAN_PATH"],
    "materialized_component_objects": materialized_objects, "commands": []
}


def save():
    helper.put(results / "receipt.json", record)


def run(label, command):
    stdout, stderr = results / (label + ".stdout"), results / (label + ".stderr")
    start = time.monotonic()
    step = {"label": label, "command": command, "cwd": str(repo),
            "started_utc": dt.datetime.now(dt.timezone.utc).isoformat()}
    record["commands"].append(step)
    save()
    with stdout.open("wb") as out, stderr.open("wb") as err:
        result = subprocess.run(command, cwd=repo, env=env, stdout=out, stderr=err, timeout=1800)
    step.update({"exit_code": result.returncode, "elapsed_seconds": time.monotonic()-start,
                 "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                 "stdout_sha256": helper.file_hash(stdout), "stderr_sha256": helper.file_hash(stderr)})
    save()
    assert result.returncode == 0 and stderr.read_bytes() == b"", step
    return stdout.read_text()


try:
    save()
    output = run("compile", [str(sdk / "bin/lean"), "-R", str(repo),
        *config["compiler_flags"], *config["new_source_flags"],
        "-o", str(source.with_suffix(".olean")), str(source)])
    actual = []
    for theorem, phrase, body in helper.REPORT.findall(output):
        axioms = [a.strip() for a in body.split(",") if a.strip()]
        assert set(axioms) <= helper.ALLOWED
        actual.append({"declaration": theorem, "axioms": axioms})
    expected = ["E107SemanticAssembly3823." + x for x in [
        "all990Refuted_of_remaining", "rows_false_of_remaining", "registered_H2_of_remaining"]]
    assert [x["declaration"] for x in actual] == expected
    assert not helper.REPORT.sub("", output).strip()
    record["exact_named_axiom_reports"] = actual
    record["object_sha256"] = helper.file_hash(source.with_suffix(".olean"))
    replay = run("kernel", [str(sdk / "bin/leanchecker"), "--verbose", module])
    assert replay == "replaying " + module + "\n"
    assert helper.file_hash(source) == record["source_sha256"]
    assert helper.file_hash(component_receipt) == record["component_receipt_sha256"]
    assert helper.file_hash(semantic_path) == record["semantic_index_sha256"]
    assert helper.file_hash(Path(__file__)) == record["driver_sha256"]
    assert helper.file_hash(source.with_suffix(".olean")) == record["object_sha256"]
    for item in materialized_objects:
        assert helper.file_hash(Path(item["path"])) == item["sha256"]
    record["status"] = "PASS: conditional on remaining808"
    save()
    print(json.dumps({"status": record["status"], "receipt_sha256": helper.file_hash(results / "receipt.json")}), flush=True)
except BaseException as error:
    record.update({"status": "FAILED", "error": repr(error)})
    save()
    raise
