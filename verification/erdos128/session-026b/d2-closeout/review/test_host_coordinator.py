#!/usr/bin/env python3
"""Offline coordinator boundary tests; no original archives or proof jobs."""
import ast
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).absolute().parents[1]
spec = importlib.util.spec_from_file_location("reviewed_host_coordinator", ROOT / "controls/run_receipt_audit.py")
host = importlib.util.module_from_spec(spec)
spec.loader.exec_module(host)
ROWS = []


def case(name, fn, reject=False):
    try:
        detail = fn()
    except Exception as error:
        ok = reject
        ROWS.append({"name": name, "passed": ok, "expected": "reject" if reject else "accept",
                     "observed": "rejected", "error_type": type(error).__name__, "message": str(error)})
    else:
        ok = not reject
        ROWS.append({"name": name, "passed": ok, "expected": "reject" if reject else "accept",
                     "observed": "accepted", "detail": detail})
    if not ok:
        raise AssertionError("Unexpected focused result: " + name)


def changed(data, path, value):
    out = copy.deepcopy(data)
    cur = out
    for key in path[:-1]:
        cur = cur[key]
    cur[path[-1]] = value
    return out


def metadata_checks():
    base = ROOT / "eligibility"
    data = [json.loads((base / p).read_text()) for p in ("actual-run.json", "actual-jobs.json", "actual-artifacts.json", "original-archive-index.json")]
    case("all actual original26jobs/50artifacts and25durable ZIP identities", lambda: len(host.validate_metadata(*data)))
    for name, slot, path, value in [
        ("failed original run", 0, ["conclusion"], "failure"),
        ("different original attempt", 0, ["run_attempt"], 2),
        ("wrong original source", 0, ["head_sha"], "0" * 40),
        ("unsuccessful original job", 1, ["jobs", 0, "conclusion"], "failure"),
        ("incomplete jobs page", 1, ["total_count"], 27),
        ("incomplete artifacts page", 2, ["total_count"], 51),
        ("expired original artifact", 2, ["artifacts", 0, "expired"], True),
        ("different artifact source", 2, ["artifacts", 0, "workflow_run", "head_sha"], "0" * 40),
        ("durable archive digest substitution", 3, ["raw_artifacts", 0, "sha256"], "0" * 64),
        ("durable archive byte-count substitution", 3, ["raw_artifacts", 0, "bytes"], 1),
    ]:
        args = list(data)
        args[slot] = changed(args[slot], path, value)
        case(name, lambda args=args: host.validate_metadata(*args), reject=True)


def ownership_checks():
    repo = ROOT.parent / "e128-coordination-026b"
    claim_raw = subprocess.check_output(["git", "-C", str(repo), "show", host.CLAIM + ":" + host.CLAIM_PATH])
    ledger = subprocess.check_output(["git", "-C", str(repo), "show", host.CLAIM + ":SWARM_STATE.md"]).decode()
    case("exact immutable original claim binding", lambda: host.need(host.binding(claim_raw) == host.INITIAL_CLAIM_PIN, "Wrong original claim bytes"))
    claim = json.loads(claim_raw)
    case("actual original successor claim fields", lambda: host.validate_claim(claim))
    case("complete original ledger accepts actual claim despite historicalTRANSFERRED prose", lambda: host.latest_scope_record(ledger))
    for name, update in [("foreign current owner", {"session_id": "sess-other"}), ("current scope released", {"status": "PROVED_RELEASED"}),
                         ("current scope transferred", {"status": "TRANSFERRED"}), ("current scope suffix", {"scope": host.SCOPE + "_other"})]:
        case(name, lambda update=update: host.validate_claim(dict(claim, **update)), reject=True)
    for name, suffix, reject in [
        ("later canonical OPEN", "OPEN: " + host.SCOPE, True),
        ("later canonical released", "PROVED_RELEASED(" + host.SESSION + "): " + host.SCOPE, True),
        ("later canonical foreign takeover", "CLAIMED(sess-20261214-9999-other, 2026-12-14T13:00:00Z): " + host.SCOPE, True),
        ("later scope-first transfer", host.SCOPE + ": TRANSFERRED(sess-other)", True),
        ("later table release", "| " + host.SCOPE + " | PROVED_RELEASED(" + host.SESSION + ") | evidence |", True),
        ("another scope suffix cannot release", "OPEN: " + host.SCOPE + "_other", False),
        ("incidental prose OPEN does not release", "Root OPEN proof gap mentions " + host.SCOPE + " without a scope status.", False),
        ("unrelated scope takeover neutral", "CLAIMED(sess-other): unrelated_scope", False),
        ("later canonical own claim retained", "CLAIMED(" + host.SESSION + ", 2026-12-14T13:00:00Z): " + host.SCOPE + " preserves prior TRANSFERRED history.", False),
    ]:
        case(name, lambda suffix=suffix: host.latest_scope_record(ledger + "\n" + suffix + "\n"), reject=reject)
    case("scope suffix cannot create ownership", lambda: host.latest_scope_record("CLAIMED(" + host.SESSION + "): " + host.SCOPE + "_other"), reject=True)
    case("absent scope cannot authorize", lambda: host.latest_scope_record("OPEN: unrelated"), reject=True)


def make_zip(entries):
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, body, mode in entries:
            info = zipfile.ZipInfo(name)
            info.external_attr = mode << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, body)
    return out.getvalue()


def zip_checks(work):
    sequence = 0
    def extract(entries, corrupt=False):
        nonlocal sequence
        sequence += 1
        root = work / ("zip-" + str(sequence))
        root.mkdir()
        raw = make_zip(entries)
        if corrupt:
            # Corrupt the central-directory CRC, preserving parseable ZIP framing.
            data = bytearray(raw)
            pos = data.index(b"PK\x01\x02") + 16
            data[pos] ^= 1
            raw = bytes(data)
        archive, dest = root / "input.zip", root / "extracted"
        archive.write_bytes(raw)
        try:
            result = host.safe_final_extract(archive, dest)
        except Exception:
            host.need(not dest.exists(), "Refusal happened after extraction write")
            raise
        host.need((dest / "dir/a.txt").read_bytes() == b"small fixture\n", "Valid ZIP output changed")
        return result
    good = [("dir/", b"", stat.S_IFDIR | 0o755), ("dir/a.txt", b"small fixture\n", stat.S_IFREG | 0o644)]
    case("complete final-ZIP preflight precedes valid extraction", lambda: extract(good))
    case("traversal rejected before any write", lambda: extract([("../escape", b"x", stat.S_IFREG)]), reject=True)
    case("absolute path rejected before any write", lambda: extract([("/escape", b"x", stat.S_IFREG)]), reject=True)
    case("backslash path rejected before any write", lambda: extract([("dir\\escape", b"x", stat.S_IFREG)]), reject=True)
    case("symlink rejected before any write", lambda: extract([("link", b"target", stat.S_IFLNK | 0o777)]), reject=True)
    case("file-directory collision rejected before any write", lambda: extract([("dir", b"x", stat.S_IFREG), ("dir/a", b"x", stat.S_IFREG)]), reject=True)
    case("directory/file duplicate rejected before any write", lambda: extract([("dir/", b"", stat.S_IFDIR), ("dir", b"x", stat.S_IFREG)]), reject=True)
    case("CRC error rejected before any write", lambda: extract(good, True), reject=True)
    case("nonempty directory rejected before any write", lambda: extract([("dir/", b"x", stat.S_IFDIR)]), reject=True)
    existing = work / "existing-extraction"
    existing.mkdir()
    archive = work / "empty.zip"
    archive.write_bytes(make_zip(good))
    case("existing extraction is never overwritten", lambda: host.safe_final_extract(archive, existing), reject=True)


def subprocess_checks(work):
    # Synthetic process/receipt mechanics only, not any mathematical evidence.
    out, cwd = work / "synthetic-output", work / "synthetic-cwd"
    out.mkdir()
    cwd.mkdir()
    script = cwd / "synthetic_reader.py"
    script.write_text("import json,pathlib,sys\np=pathlib.Path(sys.argv[1]);p.write_text(json.dumps({'fixture_only':True})+'\\n')\nprint('synthetic transport fixture only')\n")
    report = out / "readers/s00/receipt-authentication.json"
    case("real subprocess invocation/streams/exit retained for a transport-only fixture", lambda: host.invoke_reader(out, "s00", [sys.executable, "-I", str(script), str(report)], cwd, report, 5))
    failed = cwd / "synthetic_failure.py"
    failed.write_text("import sys\nprint('synthetic failure',file=sys.stderr)\nsys.exit(7)\n")
    report = out / "readers/s01/receipt-authentication.json"
    case("actual nonzero reader preserves invocation and stderr", lambda: host.invoke_reader(out, "s01", [sys.executable, "-I", str(failed)], cwd, report, 5), reject=True)
    inv = json.loads((out / "readers/s01/invocation.json").read_text())
    case("failed prefix records actual exit7 with no invented report", lambda: host.need(inv["exit_code"] == 7 and inv["report"] is None and (out / "readers/s01/stderr.txt").read_text() == "synthetic failure\n", "Failure prefix changed"))
    hang = cwd / "synthetic_timeout.py"
    hang.write_text("import time\ntime.sleep(2)\n")
    report = out / "readers/s02/receipt-authentication.json"
    case("bounded synthetic reader timeout preserves actual signal exit", lambda: host.invoke_reader(out, "s02", [sys.executable, "-I", str(hang)], cwd, report, 0.1), reject=True)
    inv = json.loads((out / "readers/s02/invocation.json").read_text())
    case("timeout is explicit and never success", lambda: host.need(inv["timed_out"] and inv["exit_code"] == -9 and inv["report"] is None, "Wrong timeout record"))
    commands = host.Commands(out)
    state = {"status": host.FAILED_STATUS, "complete": False, "audit_activation_commit": "0" * 40}
    host.finalize_output(out, state, commands)
    manifest = json.loads((out / "AUDIT_OUTPUT_MANIFEST.json").read_text())
    actual = sorted(p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file() and p.name != "AUDIT_OUTPUT_MANIFEST.json")
    case("manifest covers complete successful/failed process prefix and itself is excluded", lambda: host.need([r["path"] for r in manifest["files"]] == actual and all(host.file_binding(out / row["path"]) == host.bound(row) for row in manifest["files"]), "Incomplete output manifest"))


def static_checks(work):
    import yaml
    source = (ROOT / "controls/run_receipt_audit.py").read_text()
    ast.parse(source)
    case("coordinator Python parses", lambda: {"bytes": len(source.encode())})
    workflow_path = ROOT / "controls/prepared-workflow.yml"
    raw = workflow_path.read_text()
    workflow = yaml.load(raw, Loader=yaml.BaseLoader)
    case("inert template has exactly two immutable replacements", lambda: host.need(raw.count("@@SOURCE_PACKET_COMMIT@@") == raw.count("@@SOURCE_MANIFEST_SHA256@@") == 1 and set(re.findall(r"@@[^@]+@@", raw)) == {"@@SOURCE_PACKET_COMMIT@@", "@@SOURCE_MANIFEST_SHA256@@"}, "Template placeholder mismatch"))
    case("workflow sole trigger is exact new path/branch", lambda: host.need(workflow["on"] == {"push": {"branches": [host.BRANCH], "paths": [host.WORKFLOW_PATH]}}, "Unexpected workflow trigger"))
    case("workflow GitHub permissions read-only", lambda: host.need(workflow["permissions"] == {"contents": "read", "actions": "read"}, "Unexpected token permission"))
    job = workflow["jobs"]["receipt-audit"]
    steps = job["steps"]
    uses = [step for step in steps if "uses" in step]
    case("pinned checkout/upload actions and no persisted credentials", lambda: host.need([x["uses"] for x in uses] == ["actions/checkout@11d5960a326750d5838078e36cf38b85af677262", "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"] and uses[0]["with"]["persist-credentials"] == "false", "Action identity or credential persistence changed"))
    case("upload includes only new output directory and always runs", lambda: host.need(uses[1]["if"] == "always()" and uses[1]["with"]["path"] == "${{ env.AUDIT_OUTPUT }}" and uses[1]["with"]["name"] == "e128-d2-receipt-audit-session-026b-${{ github.run_id }}-${{ github.run_attempt }}", "Unexpected artifact scope"))
    for number, step in enumerate(steps):
        if "run" not in step:
            continue
        script = work / ("workflow-" + str(number) + ".sh")
        script.write_text(step["run"])
        completed = subprocess.run(["bash", "-n", str(script)], capture_output=True)
        case("workflow Bash block parses " + str(number), lambda completed=completed: host.need(completed.returncode == 0 and not completed.stderr, "Bash parse failed"))
        blocks = re.findall(r"python3 -I - <<'PY'\n(.*?)\nPY", step["run"], re.S)
        for index, block in enumerate(blocks):
            case("workflow inline Python parses " + str(number) + ":" + str(index), lambda block=block: ast.parse(block) is not None)
    git_commands = []
    for call in ast.walk(ast.parse(source)):
        if not isinstance(call, ast.Call):
            continue
        if isinstance(call.func, ast.Name) and call.func.id in {"git_output", "git_text"} and len(call.args) >= 4:
            vector = call.args[3]
            if isinstance(vector, ast.List) and vector.elts and isinstance(vector.elts[0], ast.Constant):
                git_commands.append(vector.elts[0].value)
        if isinstance(call.func, ast.Attribute) and call.func.attr == "run" and call.args and isinstance(call.args[0], ast.List):
            vector = call.args[0].elts
            if len(vector) >= 4 and isinstance(vector[0], ast.Constant) and vector[0].value == "git":
                if isinstance(vector[3], ast.Starred) and isinstance(vector[3].value, ast.Name) and vector[3].value.id == "args":
                    # git_output forwards only the separately enumerated Git argv lists.
                    continue
                host.need(isinstance(vector[3], ast.Constant), "Nonliteral Git subcommand")
                git_commands.append(vector[3].value)
    case("coordinator argv uses only read-only Git operations and no native proof executable", lambda: host.need(bool(git_commands) and set(git_commands) <= {"fetch", "show", "rev-parse", "merge-base"} and not re.search(r'\[\s*[\"\'](?:lean|leanchecker|lake)[\"\']', source), "Unexpected Git/native command argv"))


def main():
    with tempfile.TemporaryDirectory(prefix="host-static-", dir=ROOT / "review") as folder:
        work = Path(folder)
        metadata_checks()
        ownership_checks()
        zip_checks(work)
        subprocess_checks(work)
        static_checks(work)
    source = ROOT / "controls/run_receipt_audit.py"
    workflow = ROOT / "controls/prepared-workflow.yml"
    result = {"schema_version": 1, "session_id": host.SESSION, "scope": host.SCOPE,
              "status": "PASS_OFFLINE_COORDINATOR_BOUNDARIES" if all(x["passed"] for x in ROWS) else "FAIL",
              "driver": {"path": str(source), **host.file_binding(source)},
              "workflow": {"path": str(workflow), **host.file_binding(workflow)},
              "checks": ROWS, "checked_count": len(ROWS),
              "original_archives_downloaded": False, "original_reader_executed": False, "final_reader_executed": False,
              "new_lean_or_kernel_execution": False, "native_or_mathematical_success_inferred": False,
              "test_scope": "Actual captured metadata and immutable original claim; synthetic bounded transport/path/process mechanics only."}
    target = ROOT / "review/host-coordinator-static-tests.json"
    if target.exists():
        raise FileExistsError("Preserve the first focused test receipt")
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "checks": len(ROWS), "report": host.file_binding(target)}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        path = ROOT / "review/host-coordinator-static-failure.json"
        if not path.exists():
            path.write_text(json.dumps({"status": "FAILED_OFFLINE_TEST", "type": type(error).__name__, "message": str(error), "checks": ROWS,
                                       "original_archives_downloaded": False, "native_or_mathematical_success_inferred": False}, indent=2, sort_keys=True) + "\n")
        raise
