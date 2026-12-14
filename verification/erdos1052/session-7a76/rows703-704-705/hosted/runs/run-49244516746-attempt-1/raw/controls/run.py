#!/usr/bin/env python3
"""Sequential, isolated hosted generation and canonical gates for rows703/704/705."""
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import traceback
from datetime import datetime, timezone

SESSION = "sess-20261214-0603-7a76"
CLAIM = "fa6d47d0b10be51f8057bf99f62a86647745c670"
CONTROL = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
WORK = ROOT / "ci-work"
ROWS = (703, 704, 705)
OVERALL_EXECUTION_SECONDS = 16200.0
MAX_ROW_SECONDS = 7200.0
WORKFLOW_JOB_SECONDS = 18000.0
PINS = {
    "runtime_bootstrap.py": "fd857fbeaa40e37bc6b0c49f944a0dde7146748cea9bf1dc55aa69c27b883c66",
    "publish.py": "c42327399873cac38977fa4b5fd8b257dfd53ffe1eaf79a0cd9475ca56722479",
    "request.json": "036a9e013c202d39b305a1bd45f13fcc985cca5ad9979249ea60fe5f714cad3c",
    "Row703Contract.lean": "5bfa16f5d1759807117f15e17bdc6e0ca90181ee8106aed9dbd96104003c0663",
    "Row704Contract.lean": "0e5a6e15cf8c8cbe866ce170a2fea1854ec989ce7297e03013c7e53332ed65bf",
    "Row705Contract.lean": "6b3797ea55e6b7351a5dba3219f119307d7b9f2f686d458f90db9361a9c47838",
    "metadata703.json": "3116aebd7784a8af6aeeac46642b742f3a3c71ddb08d4cd18fca77b31fbf9518",
    "metadata704.json": "dcc84e578291078044e6d668f98e152c7b589d139b858687b506a3987ee5c98c",
    "metadata705.json": "2986ce3ce03a50684de47e9a37301114f46b66d7a2a35720cf81fd0c4e1185b0",
    "reconstruct.py": "69c8daefdcd3510690afcd8d2ba4e2ef115053f0d328ae212c83164320b2c8ab",
    "source-origins.json": "3fa4101673c156321abe14b3a00d62c479bc47f298b2e51bde5638808c0ddfc4",
    "row-specs.json": "4fc49de00c660004eb2f864a95466be1892f0ef8947e1028f6eb11d69c0e8412",
    "GenerateRow.lean.in": "19e90e1820955f2e0b4ad37b855f70ef89f56e568a327ee1ce8df7d4ab7fded2",
    "generate_modules.py": "81a75e7e8b41c1ca14b497852031862403d5a109d7c48d168bd1f1a3cee67d3c"
}
DEPENDENCIES = [
    ("PureNumericDefault.lean", "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"),
    ("lemmas/H3ResidualF2f3/Composition.lean", "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b"),
    ("lemmas/H3SegmentedF2f3/Adapter.lean", "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"),
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class OverallBudgetExpired(TimeoutError):
    pass


def row_budget(overall_deadline, now=None):
    """Allocate only time remaining in the shared execution-stage budget."""
    now = time.monotonic() if now is None else now
    remaining = overall_deadline - now
    if not math.isfinite(remaining) or remaining <= 0:
        raise OverallBudgetExpired("Overall execution budget exhausted before the next row")
    return min(MAX_ROW_SECONDS, remaining)


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            value.update(block)
    return value.hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def check_pins():
    for name, expected in PINS.items():
        require(len(expected) == 64 and all(c in "0123456789abcdef" for c in expected),
                "Control has no reviewed digest: " + name)
        require(digest(CONTROL / name) == expected, "Reviewed control changed: " + name)


def natural(value):
    return type(value) is int and value >= 0


def check_cursor(cursor):
    require(type(cursor) is list and len(cursor) == 2 and type(cursor[0]) is list and natural(cursor[1]),
            "Invalid full cursor")
    for item in cursor[0]:
        require(type(item) is list and len(item) == 2 and natural(item[0]), "Invalid pending item")
        state = item[1]
        if state is None:
            continue
        require(type(state) is dict and set(state) == {"lower", "tags", "ratio"}, "Incomplete full state")
        require(natural(state["lower"]) and type(state["tags"]) is list and all(natural(t) for t in state["tags"]),
                "Invalid full state fields")
        require(type(state["ratio"]) is list and len(state["ratio"]) == 2 and all(natural(v) for v in state["ratio"]),
                "Invalid full ratio")


def expanded_code(word):
    digits = []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    code = 0
    for digit in reversed(digits):
        code = digit + 9 * code
    return code, digits


def check_trace(row, output, reconstruction):
    metadata = json.loads((CONTROL / f"metadata{row}.json").read_text())
    original = metadata["row"]
    trace_path = output / "generated-source" / f"row{row}-cursors.json"
    trace = json.loads(trace_path.read_text())
    packed = int(original["certificate"], 16)
    code, digits = expanded_code(packed >> 7)
    require((trace["session_id"], trace["row"], trace["w"], trace["e"], trace["mode"], trace["position"], trace["packed"]) ==
            (SESSION, row, original["base"], 53, original["mode"], original["original_index"], packed),
            "Generated trace does not match the original literal row")
    require(trace["cutoff"] == 2 ** original["cutoff_exponent"] == 2 ** (packed % 128), "Cutoff differs")
    require(trace["encoded_actions"] == len(digits) == original["encoded_actions"], "Encoded action count differs")
    actual = trace["actual_actions"]
    require(natural(actual) and len(digits) <= actual <= 4096 and trace["actions"] == actual,
            "Actual action count is outside the declared generation scope")
    require(trace["zero_code_tail_actions"] == actual - len(digits), "Zero-code tail accounting differs")
    require(trace["segment_fuel_bound"] == 16 and trace["generation_action_cap"] == 4096,
            "Generation policy changed")
    fuels = trace["segment_fuels"]
    require(type(fuels) is list and fuels and all(type(f) is int and 1 <= f <= 16 for f in fuels), "Invalid segment fuels")
    require(all(f == 16 for f in fuels[:-1]) and sum(fuels) == actual, "Segment consumption does not cover the trace")
    prefixes = [0]
    for fuel in fuels:
        prefixes.append(prefixes[-1] + fuel)
    require(trace["prefix_actions"] == prefixes, "Prefix consumption differs")
    cursors = trace["cursors"]
    require(type(cursors) is list and len(cursors) == len(fuels) + 1, "Cursor count differs")
    for i, cursor in enumerate(cursors):
        check_cursor(cursor)
        require(cursor[1] == code // (9 ** prefixes[i]), "Remaining code does not match consumed digits")
        require(i == len(fuels) or bool(cursor[0]), "Trace has an early empty frontier")
    initial = [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
    require(cursors[0] == initial and cursors[-1] == [[], 0], "Initial or actual terminal cursor differs")
    probe = trace["terminal_probe"]
    require(type(probe) is list and len(probe) == fuels[-1] + 1 and probe[0] == cursors[-2] and probe[-1] == [[], 0],
            "Final one-action terminal probe is incomplete")
    for i, cursor in enumerate(probe):
        check_cursor(cursor)
        require(cursor[1] == cursors[-2][1] // (9 ** i), "Terminal probe code consumption differs")
        require(i == fuels[-1] or bool(cursor[0]), "Terminal probe records unused fuel as real work")
    expected = {"actual_actions": actual, "encoded_actions": len(digits), "zero_code_tail_actions": actual - len(digits),
                "segments": len(fuels), "canonical_modules": len(fuels) + 6,
                "canonical_axiom_targets": len(fuels) + 23, "canonical_commands": 2 * len(fuels) + 15}
    require(all(reconstruction.get(key) == value for key, value in expected.items()), "Reconstruction coverage accounting differs")
    return metadata, expected, digest(trace_path)


def expected_targets(row, count):
    targets = ["H3ResidualF2f3." + name for name in
               ["residual_singleton", "child_splice", "decode_succ", "advance_preserves_residual", "compose_segments",
                "decode_of_advance", "decode_of_segment_and_residual", "run_of_residual", "run_of_advance",
                "test_of_residual", "test_of_advance"]]
    targets += ["H3SegmentedF2f3." + name for name in
                ["cachedAdvance_eq", "checkSegment_sound", "checkSegment_preserves_residual"]]
    namespace = f"E1052Session7a76.Row{row}"
    targets += [namespace + "." + name for name in
                ["initial", "cutoff_exact"] + [f"segment{i:02}" for i in range(count)] +
                ["residual_closed", "position", "accepted", "closed"]]
    targets += [namespace + "Review." + name for name in ["position_exact", "accepted_exact", "closed_exact"]]
    return targets


def check_canonical(row, output, reconstruction, shared):
    metadata, expected, trace_sha = check_trace(row, output, reconstruction)
    manifest_path = output / "canonical-source-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    canonical_path = output / "canonical/result.json"
    canonical = json.loads(canonical_path.read_text())
    require(manifest["claim_commit"] == CLAIM and manifest["session_id"] == SESSION,
            "Wrong canonical ownership")
    require(manifest["source_commit"] is None and manifest["generation_control_commit"] == os.environ["GITHUB_SHA"],
            "Generated source origin is incorrectly described as preexisting Git source")
    count = expected["segments"]
    prefix = f"lemmas/E1052Session7a76/Row{row}/"
    paths = [path for path, _ in DEPENDENCIES]
    paths += [prefix + name + ".lean" for name in
              ["Cursors"] + [f"Segment{i:02}" for i in range(count)] + ["Final"]]
    contract = f"review/Row{row}Contract.lean"
    paths.append(contract)
    require([entry["path"] for entry in manifest["sources"]] == paths and
            [entry["module"] for entry in manifest["sources"]] == [path[:-5].replace("/", ".") for path in paths],
            "Canonical source closure differs")
    require(manifest["contract_module"] == f"review.Row{row}Contract", "Wrong independent contract module")
    for entry, (path, expected_sha) in zip(manifest["sources"][:3], DEPENDENCIES):
        require(entry["path"] == path and entry["sha256"] == expected_sha, "Frozen dependency changed")
    require(manifest["sources"][-1]["sha256"] == PINS[f"Row{row}Contract.lean"], "Literal contract changed")
    original = metadata["row"]
    required_inputs = {"original/" + original["module"] + ".lean": original["source_sha256"],
                       "original/remaining-manifest.json": metadata["original_manifest"]["sha256"]}
    require({entry["path"]: entry["sha256"] for entry in manifest["inputs"]} == required_inputs,
            "Canonical original input binding differs")
    targets = expected_targets(row, count)
    require(manifest["axiom_targets"] == targets and len(targets) == expected["canonical_axiom_targets"],
            "Named theorem coverage differs")
    require(canonical["status"] == "passed" and canonical["commands_total"] == canonical["commands_passed"] == expected["canonical_commands"],
            "Canonical gate failed or has incomplete command coverage")
    require([report["declaration"] for report in canonical["axiom_reports"]] == targets,
            "Canonical axiom report inventory differs")
    require(all(set(report["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
                for report in canonical["axiom_reports"]), "Unapproved theorem axiom")
    require(canonical["source_manifest_sha256"] == reconstruction["canonical_manifest_sha256"] == digest(manifest_path) and
            canonical["runner_sha256"] == shared.RUNNER_SHA and canonical["runtime_manifest_sha256"] == shared.RUNTIME_SHA and
            canonical["scope"] == manifest["scope"] and canonical.get("finished_utc"), "Canonical identities differ")
    require(canonical["compile_seconds"] == canonical["kernel_seconds"] == 300 and canonical["memory_mib"] == 3500,
            "Canonical resource caps changed")
    require(canonical["stock_checker_verdict"] is None and canonical["upstream_publication"] is None,
            "Out-of-scope canonical verdict")
    require(reconstruction["canonical_receipt_sha256"] == digest(canonical_path), "Final receipt hash differs")
    return {**expected, "trace_sha256": trace_sha, "canonical_receipt_sha256": digest(canonical_path),
            "canonical_manifest_sha256": digest(manifest_path)}


def run_row(row, runtime, shared, overall_deadline):
    allocated = row_budget(overall_deadline)
    row_deadline = min(time.monotonic() + allocated, overall_deadline)
    result = {"row": row, "status": "failed", "started_utc": utc(), "outer_wall_seconds": allocated,
              "remaining_overall_seconds_at_start": max(0.0, overall_deadline - time.monotonic())}
    process = None
    observed = set()
    output = WORK / f"row{row}"
    try:
        argv = [sys.executable, "-I", "-u", str(CONTROL / "reconstruct.py"), "--row", str(row),
                "--outer-seconds", str(allocated),
                "--toolchain", str(runtime), "--runtime-manifest", str(WORK / "runtime-manifest.json"),
                "--runner", str(WORK / "verify.py"), "--output", str(output)]
        result.update({"argv": argv, "cwd": str(ROOT)})
        # Credentials reach only immutable GitHub input retrieval in the controller.
        # Every Lean process receives the separately whitelisted verifier environment.
        environment = {key: os.environ[key] for key in
                       ("PATH", "LANG", "LC_ALL", "TMPDIR", "GITHUB_WORKSPACE", "GITHUB_SHA", "GITHUB_TOKEN")
                       if key in os.environ}
        with (WORK / f"row{row}.stdout").open("wb") as stdout, (WORK / f"row{row}.stderr").open("wb") as stderr:
            process = subprocess.Popen(argv, cwd=ROOT, env=environment, stdin=subprocess.DEVNULL,
                                       stdout=stdout, stderr=stderr, start_new_session=True)
            while True:
                observed = shared.descendants(observed | {process.pid})
                remaining = row_deadline - time.monotonic()
                if remaining <= 0:
                    result["outer_timeout"] = True
                    result["descendant_cleanup"] = shared.terminate_tree(process, observed)
                    result["exit_code"] = process.returncode
                    raise TimeoutError("Allocated row execution budget exhausted; individual 300-second caps unchanged")
                try:
                    code = process.wait(timeout=min(20, remaining))
                    break
                except subprocess.TimeoutExpired:
                    current = output / "canonical/commands.json"
                    if current.exists():
                        try:
                            commands = json.loads(current.read_text())
                            print("Row", row, "canonical commands", len(commands), commands[-1]["label"], commands[-1]["status"], flush=True)
                        except (ValueError, KeyError, IndexError):
                            pass
                    else:
                        print("Row", row, "is preparing pinned inputs or untrusted full-state data", flush=True)
        result["exit_code"] = code
        path = output / "reconstruction-result.json"
        require(path.is_file(), "No terminal generation receipt")
        reconstruction = json.loads(path.read_text())
        require(code == 0 and reconstruction["status"] == "passed" and reconstruction["run_kind"] == "NEW_HOSTED_GENERATION",
                "Row generation or canonical gate failed")
        require(reconstruction["row"] == row, "Wrong reconstructed row")
        require(reconstruction["outer_reconstruction_seconds"] == allocated and
                reconstruction["outer_deadline_from_module_start"] is True,
                "Child reconstruction deadline does not match its allocated remaining budget")
        result.update(check_canonical(row, output, reconstruction, shared))
        check_pins()
        if time.monotonic() >= row_deadline:
            result["outer_timeout"] = True
            raise TimeoutError("Allocated row budget expired before receipt acceptance")
        result.update({"status": "passed", "reconstruction_receipt_sha256": digest(path)})
    except BaseException as exc:
        result["status"] = "failed"
        result["failure"] = type(exc).__name__ + ": " + str(exc)
        result["traceback"] = traceback.format_exc()
        if isinstance(exc, OverallBudgetExpired):
            result["overall_timeout"] = True
        if isinstance(exc, InterruptedError):
            result["interrupted"] = True
            result["unsafe_to_continue"] = True
        if process is not None and "descendant_cleanup" not in result and (process.poll() is None or observed):
            result["descendant_cleanup"] = shared.terminate_tree(process, observed)
            result["exit_code"] = process.returncode
        if result.get("descendant_cleanup", {}).get("running_survivors"):
            result["unsafe_to_continue"] = True
    finally:
        result["finished_utc"] = utc()
        for stream in ("stdout", "stderr"):
            path = WORK / f"row{row}.{stream}"
            if path.exists():
                result[stream] = {"path": str(path.relative_to(WORK)), "bytes": path.stat().st_size, "sha256": digest(path)}
        write_json(WORK / f"row{row}-status.json", result)
    return result


def package_readable_lean(shared, summary):
    shared.package(summary)
    publication = WORK / "publication"
    readable = []
    for row in ROWS:
        for source in sorted((WORK / f"row{row}").rglob("*.lean")):
            if not source.is_file():
                continue
            require(not source.is_symlink(), "Lean evidence is a symlink")
            target = publication / "readable-lean" / source.relative_to(WORK)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            readable.append({"path": str(target.relative_to(publication)), "bytes": target.stat().st_size, "sha256": digest(target)})
    write_json(publication / "readable-lean-index.json", readable)
    files = [path for path in sorted(publication.rglob("*")) if path.is_file() and path != publication / "SHA256SUMS"]
    (publication / "SHA256SUMS").write_text(
        "".join(digest(path) + "  " + str(path.relative_to(publication)) + "\n" for path in files))


def main():
    execution_started = time.monotonic()
    overall_deadline = execution_started + OVERALL_EXECUTION_SECONDS
    require(not WORK.exists(), "Refusing to overwrite a previous hosted run")
    WORK.mkdir()
    (WORK / "setup-logs").mkdir()
    (WORK / "controls").mkdir()
    summary = {"session_id": SESSION, "claim_commit": CLAIM, "run_id": os.environ["GITHUB_RUN_ID"],
               "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "workflow_commit": os.environ["GITHUB_SHA"],
               "status": "failed", "started_utc": utc(), "rows": [],
               "scope": "Exact original row703, row704 and row705 theorem triples only. No whole-H3, stock-checker, upstream publication or merge verdict.",
               "resource_limits": {"per_command_seconds": 300, "memory_mib": 3500, "outer_row_seconds": MAX_ROW_SECONDS,
                                   "overall_execution_seconds": OVERALL_EXECUTION_SECONDS,
                                   "packaging_publication_margin_seconds": WORKFLOW_JOB_SECONDS - OVERALL_EXECUTION_SECONDS}}
    shared = None
    try:
        for source in sorted(CONTROL.iterdir()):
            if source.is_file() and not source.is_symlink():
                shutil.copyfile(source, WORK / "controls" / source.name)
        check_pins()
        require(json.loads((CONTROL / "request.json").read_text()) ==
                {"enabled": True, "request_id": "rows703-704-705-hosted-generation-7a76-v1", "rows": list(ROWS), "session_id": SESSION},
                "Unexpected or disabled request")
        spec = importlib.util.spec_from_file_location("shared_bootstrap", CONTROL / "runtime_bootstrap.py")
        shared = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(shared)
        runtime, _, receipt = shared.prepare_runtime()
        summary["runtime_prepare"] = receipt
        for i, row in enumerate(ROWS):
            if time.monotonic() >= overall_deadline:
                summary["rows"].extend({"row": skipped, "status": "not_started",
                                        "failure": "Overall execution budget exhausted before this row",
                                        "finished_utc": utc()} for skipped in ROWS[i:])
                raise OverallBudgetExpired("Overall execution budget exhausted; remaining rows were not started")
            print("Starting generation and canonical gate for row", row, flush=True)
            summary["rows"].append(run_row(row, runtime, shared, overall_deadline))
            write_json(WORK / "summary.json", summary)
            print("Finished row", row, summary["rows"][-1]["status"], flush=True)
            if summary["rows"][-1].get("unsafe_to_continue"):
                raise RuntimeError("Owned descendant processes survived cleanup; refusing overlapping row execution")
        require(all(row["status"] == "passed" for row in summary["rows"]), "One or more exact row gates failed")
        if time.monotonic() >= overall_deadline:
            raise OverallBudgetExpired("Overall execution budget expired before final acceptance")
        summary["status"] = "passed"
    except BaseException as exc:
        summary["status"] = "failed"
        summary["failure"] = type(exc).__name__ + ": " + str(exc)
        summary["traceback"] = traceback.format_exc()
        if isinstance(exc, OverallBudgetExpired):
            summary["overall_timeout"] = True
    finally:
        # Explicit deadline checks cannot interrupt descendant cleanup or evidence packaging.
        # The remaining workflow margin is reserved for those operations and publication.
        summary["execution_elapsed_seconds"] = time.monotonic() - execution_started
        summary["finished_utc"] = utc()
        write_json(WORK / "summary.json", summary)
        if shared is not None:
            package_readable_lean(shared, summary)
        else:
            publication = WORK / "publication"
            publication.mkdir()
            shutil.copyfile(WORK / "summary.json", publication / "summary.json")
            shutil.copytree(WORK / "controls", publication / "controls")
            files = [path for path in sorted(publication.rglob("*")) if path.is_file()]
            (publication / "SHA256SUMS").write_text(
                "".join(digest(path) + "  " + str(path.relative_to(publication)) + "\n" for path in files))
    return 0 if summary["status"] == "passed" else 1


def interrupted(signum, _frame):
    raise InterruptedError(f"Received signal {signum}")


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    sys.exit(main())
