"""Join verified W406 boundary archives and kernel-check the registered finite-43 theorem."""
import argparse
import base64
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from make_zero_transport import git_blob
from prepare_development import FINAL, configure
from reuse_native import FACT_RECEIPT, PURE_CORE, PURE_HELPERS, restore
from stage_boundaries import KNOWN, assemble, file_digest

WORKER = Path("research/math-fleet/workers/w114")
HERE = Path(__file__).resolve().parent
MATRIX_SOURCE = "23307f8a60e05ceb8b28e91917fa3fc503b493ca"
RECEIPTS = HERE.parents[1] / "zero/frontier/receipts"


def write_json(path, value):
    path.write_bytes((json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))


def artifact(folder, artifact_id, digest):
    destination = folder / (str(artifact_id) + ".zip")
    if not destination.exists():
        temporary = destination.with_suffix(".part")
        for attempt in range(3):
            with temporary.open("wb") as contents:
                fetch = subprocess.run(["gh", "api", "repos/tharunekam/math-work/actions/artifacts/"
                                        + str(artifact_id) + "/zip"], stdout=contents)
            if fetch.returncode == 0 and file_digest(temporary) == digest:
                break
            if attempt == 2:
                raise ValueError("Could not obtain the pinned artifact " + str(artifact_id))
            time.sleep(2 ** attempt)
        temporary.replace(destination)
    elif file_digest(destination) != digest:
        raise ValueError("Local artifact digest differs for " + str(artifact_id))
    return destination


def stage(work, plan):
    folder = work / "final-archives"
    folder.mkdir(exist_ok=True)
    inputs = [{"kind": kind, "artifact_id": row[0], "sha256": row[1], "source_commit": row[2]}
              for kind, row in KNOWN.items()]
    ids = set()
    for item in json.loads(plan.read_text())["matrix_receipts"]:
        job = int(item["job"])
        receipt_file = RECEIPTS / (str(job) + ".json")
        if git_blob(receipt_file.read_bytes()) != item["git_blob"]:
            raise ValueError("Matrix receipt hash differs for " + str(job))
        receipt = json.loads(receipt_file.read_text())
        if (receipt["status"] != "KERNEL_VERIFIED" or receipt["job"] != job or
                receipt["proof_source"] != MATRIX_SOURCE):
            raise ValueError("Wrong checked matrix proof source or verdict")
        roots = {row["root"] for row in receipt["roots"]}
        if roots & ids or len(roots) != len(receipt["roots"]):
            raise ValueError("Duplicate reflected root in the selected native receipts")
        ids.update(roots)
        inputs.append({"kind": "reflection", "artifact_id": receipt["artifact_id"],
                       "sha256": receipt["archive_digest"].removeprefix("sha256:"),
                       "source_commit": receipt["proof_source"]})
    if len(ids) != 110:
        raise ValueError("The final integration requires all 110 post-pilot reflected roots")
    for entry in inputs:
        entry["zip"] = str(artifact(folder, entry["artifact_id"], entry["sha256"]))
    full = assemble(work / "native", inputs, work / "reflection-cache")
    if not full["source_complete"] or len(full["reflected_roots_from_source"]) != 113:
        raise ValueError("The complete original zero-cut relation was not supplied")
    facts = json.loads(FACT_RECEIPT.read_text())
    artifact(folder, facts["artifact_id"], facts["artifact_sha256"].removeprefix("sha256:"))
    write_json(work / "results/final-archive-inputs.json", inputs)


def save_checkpoint(work, phase, previous):
    report = work / "results/development-receipt.json"
    if not report.is_file():
        return previous
    try:
        current = json.loads(report.read_text())
    except json.JSONDecodeError:
        return previous
    rows = current["modules"]
    if len(rows) <= previous:
        return previous
    folder = report.parent
    chunk = {
        "status": "KERNEL_CHECKED_MODULES", "phase": phase, "worker_commit": current["worker_commit"],
        "run_id": current["run_id"], "canonical": current["canonical"], "lean": current.get("lean"),
        "first": previous, "exclusive_end": len(rows), "modules": rows[previous:],
        "axiom_stdout": {
            str(i): (folder / ("axioms-" + str(i) + ".stdout")).read_text()
            for i in range(previous, len(rows)) if rows[i]["checked_declarations"]
        },
    }
    run = os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
    name = phase + "-" + str(previous) + "-" + str(len(rows)) + ".json"
    path = "research/math-fleet/workers/w406/positive/integration/receipts/native-" + run + "/" + name
    raw = (json.dumps(chunk, ensure_ascii=False, indent=2) + "\n").encode()
    body = {"branch": "research/math-fleet/w406",
            "message": "Erdos1052: retain " + str(len(rows) - previous) + " new " + phase + " kernel verdicts",
            "content": base64.b64encode(raw).decode()}
    endpoint = "repos/tharunekam/math-work/contents/" + path
    result = subprocess.run(["gh", "api", "--method", "PUT", endpoint, "--input", "-", "--silent"],
                            input=json.dumps(body), text=True, capture_output=True)
    if result.returncode != 0:
        reconciled = subprocess.run(["gh", "api", endpoint + "?ref=research/math-fleet/w406", "--jq", ".sha"],
                                    text=True, capture_output=True)
        if reconciled.returncode or reconciled.stdout.strip() != git_blob(raw):
            print("Unpublished native checkpoint: " + result.stderr, file=sys.stderr, flush=True)
            return previous
    return len(rows)


def run_checker(work, phase, phases):
    checker = work / "evidence" / WORKER / "checker/run_development.py"
    results = work / "results"
    if results.exists():
        raise ValueError("Previous native phase has unarchived diagnostics")
    try:
        command = [sys.executable, str(checker), "check", str(work)]
        checker_env = {key: value for key, value in os.environ.items() if key not in {"GH_TOKEN", "GITHUB_TOKEN"}}
        process = subprocess.Popen(command, env=checker_env)
        saved = 0
        while True:
            try:
                code = process.wait(timeout=900)
                save_checkpoint(work, phase, saved)
                if code:
                    raise subprocess.CalledProcessError(code, command)
                break
            except subprocess.TimeoutExpired:
                saved = save_checkpoint(work, phase, saved)
    finally:
        if results.exists():
            results.replace(phases / phase)
    record = json.loads((phases / phase / "development-receipt.json").read_text())
    if record.get("exit") != 0:
        raise ValueError("Missing successful native receipt for " + phase)
    return record


def check(work):
    phases = work / "integration-phases"
    phases.mkdir()
    results = work / "results"
    results.replace(phases / "setup")
    native, evidence, formal = (work / name for name in ("native", "evidence", "formal"))
    try:
        dependencies = sorted(path.removesuffix(".olean").replace("/", ".")
                              for path in PURE_HELPERS | {PURE_CORE})
        request = configure(native, evidence, dependencies)
        write_json(phases / "pure-request.json", request)
        run_checker(work, "pure", phases)
        request = configure(native, evidence, [FINAL])
        write_json(phases / "registered-request.json", request)
        cache = restore(native, formal, evidence, phases / "pure/development-receipt.json",
                        phases / "cache-use.json", work / "reflection-cache",
                        work / "final-archives/15952247119.zip")
        record = run_checker(work, "registered", phases)
        targets = [row for row in record["modules"] if row["name"] == FINAL]
        if len(targets) != 1 or targets[0]["checked_declarations"] != ["OMA.solution"]:
            raise ValueError("Missing exact registered theorem and its axiom check")
        summary = {
            "status": "REGISTERED_THEOREM_KERNEL_VERIFIED",
            "theorem": "OMA.solution", "canonical": record["canonical"], "lean": record["lean"],
            "workflow_run": os.environ["GITHUB_RUN_ID"], "worker_commit": os.environ["GITHUB_SHA"],
            "selected_modules": request["selected_source_count"],
            "cached_or_pure_modules": len(cache["retained_from_native_evidence"]),
            "fresh_modules": len(record["modules"]), "checked_final": targets[0],
            "development_receipt_sha256": file_digest(phases / "registered/development-receipt.json"),
        }
        final_index = next(i for i, row in enumerate(record["modules"]) if row["name"] == FINAL)
        summary["final_axiom_stdout"] = (phases / "registered" / ("axioms-" + str(final_index) + ".stdout")).read_text()
        write_json(phases / "registered-summary.json", summary)
        print(json.dumps(summary), flush=True)
    finally:
        results.mkdir(exist_ok=True)
        phases.replace(results / "phases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["stage", "check"])
    parser.add_argument("workspace", type=Path)
    parser.add_argument("--plan", type=Path)
    args = parser.parse_args()
    if args.action == "stage":
        if args.plan is None:
            parser.error("stage requires the receipt plan")
        stage(args.workspace.resolve(), args.plan)
    else:
        check(args.workspace.resolve())
