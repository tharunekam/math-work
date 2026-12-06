"""Recover original proof evidence with bounded, read-only requests."""
import base64
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
import sys
import time
import traceback
from urllib.error import HTTPError
from urllib.request import Request, urlopen
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY = Path.cwd()
OUTPUT = Path(sys.argv[1]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)
REQUEST = json.loads((HERE / "request.json").read_bytes())
DEADLINE = time.monotonic() + 720
REPORT = {"started_at": datetime.now(timezone.utc).isoformat(),
          "runner": "ubuntu-slim", "native_proof_invocations": 0,
          "retrievals": [], "auditors": [], "public": []}

def sha256(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def save_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def save_report():
    save_json(OUTPUT / "recovery.json", REPORT)

def check_bytes(raw, pin):
    if "bytes" in pin:
        assert len(raw) == pin["bytes"], "source size"
    if "sha256" in pin:
        assert sha256(raw) == pin["sha256"], "source SHA256"
    expected = pin.get("git_blob", pin.get("blob"))
    if expected:
        assert git_blob(raw) == expected, "source Git blob"

def bind_sources(case, members):
    config = json.loads((REPOSITORY / case["config"]).read_bytes())
    kind = case["kind"]
    checked = []
    if kind == "stock":
        raw = members["sources/Solution.lean"]
        check_bytes(raw, {"bytes": config["source_bytes"],
                          "sha256": config["source_sha256"],
                          "git_blob": config["source_blob"]})
        actual = json.loads(members["inputs.json"])
        assert actual == {"worker": config["head"], "formal": config["formal"], **config["request"]}
        checked.append("sources/Solution.lean")
    elif kind == "modules":
        assert json.loads(members["input.json"]) == {"worker": config["source_commit"], **config["source_request"]}
        for module in config["source_request"]["modules"]:
            name = "sources/" + module["name"] + ".lean"
            check_bytes(members[name], module)
            checked.append(name)
    elif kind == "rings":
        assert git_blob(members["sources.json"]) == config["source_manifest_blob"]
        manifest = json.loads(members["sources.json"])
        assert set(manifest) == set(config["pins"])
        for name, pin in config["pins"].items():
            member = "sources/" + name + ".lean"
            check_bytes(members[member], pin)
            assert sha256(members[member]) == manifest[name]["sha256"]
            checked.append(member)
        assert json.loads(members["verification.json"])["source_commit"] == config["source_commit"]
    elif kind == "ramsey":
        core = json.loads(members["verification.json"])
        assert core["candidate_head"] == config["source_commit"]
        assert set(core["direct_sources"]) == set(config["core_oids"])
        for name, row in core["direct_sources"].items():
            member = "sources/" + (row["path"] if "formal_sha256" in row else name + ".lean")
            check_bytes(members[member], {"git_blob": config["core_oids"][name]})
            if "formal_sha256" in row:
                assert sha256(members[member]) == row["formal_sha256"]
            checked.append(member)
        for name, pin in config["square_sources"].items():
            member = "square/sources/" + name + ".lean"
            check_bytes(members[member], {"sha256": pin["sha256"], "git_blob": config["square_oids"][name]})
            checked.append(member)
    elif kind == "failed":
        pin = next(row for row in config["cases"] if row["label"] == case["label"])
        member = pin["archive_source"]
        check_bytes(members[member], {"bytes": pin["source_bytes"],
                                     "sha256": pin["source_sha256"],
                                     "git_blob": pin["source_blob"]})
        checked.append(member)
    else:
        raise AssertionError("Unknown binding kind")
    return checked

def read_members(raw):
    members = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.testzip() is None, "ZIP CRC"
        for item in archive.infolist():
            if item.is_dir():
                continue
            name = item.filename
            parts = PurePosixPath(name)
            assert not parts.is_absolute() and ".." not in parts.parts and "\\" not in name, name
            assert name not in members, "duplicate ZIP member"
            members[name] = archive.read(item)
    signed = {}
    for line in members["SHA256SUMS"].decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](?:\./)?(.+)", line)
        assert match and match[2] not in signed, line
        signed[match[2]] = match[1]
    assert set(signed) == set(members) - {"SHA256SUMS"}, "manifest coverage"
    for name, expected in signed.items():
        assert sha256(members[name]) == expected, name
    return members

def print_diagnostics(label, members):
    for name, raw in sorted(members.items()):
        base = PurePosixPath(name).name
        selected = name.startswith(("modules/", "logs/")) or base.endswith(".log")
        selected = selected or any(word in base for word in ("verdict", "stdout", "stderr"))
        selected = selected or base in {
            "verification.json", "module-results.json", "fresh-audit.txt",
            "checker.exit", "command.txt", "lean-version.txt", "package-pins.tsv"
        }
        if selected:
            print("BEGIN ORIGINAL DIAGNOSTIC " + label + " " + name + " " + sha256(raw), flush=True)
            print(raw.decode("utf-8", errors="replace"), end="", flush=True)
            print("\nEND ORIGINAL DIAGNOSTIC " + label + " " + name, flush=True)
    if "module-results.json" in members:
        state = json.loads(members["module-results.json"])
        for status in ("failed", "blocked"):
            rows = {name: row for name, row in state.items() if row.get("status") == status}
            print(status.upper() + " MODULES " + json.dumps(rows, sort_keys=True), flush=True)
        print("PASSED MODULE COUNT " + str(sum(row.get("status") == "passed" for row in state.values())), flush=True)

def retrieve(case):
    folder = OUTPUT / "originals" / case["label"]
    folder.mkdir(parents=True, exist_ok=True)
    row = {"label": case["label"], "run": case["run"], "artifact": case["artifact"],
           "started_at": datetime.now(timezone.utc).isoformat(), "ok": False}
    try:
        request = Request(case["url"], headers={"User-Agent": "math-work-original-archive-retention/1.0"})
        with urlopen(request, timeout=30) as response:
            raw = response.read()
            row["http_status"] = response.status
        assert len(raw) == case["bytes"] and sha256(raw) == case["sha256"], "original ZIP digest"
        (folder / "original.zip").write_bytes(raw)
        row.update(archive_bytes=len(raw), archive_sha256=sha256(raw), archive_git_blob=git_blob(raw))
        print("BEGIN ORIGINAL ZIP BASE64 " + case["label"] + " " + sha256(raw), flush=True)
        encoded = base64.b64encode(raw).decode("ascii")
        for start in range(0, len(encoded), 4000):
            print(encoded[start:start + 4000], flush=True)
        print("END ORIGINAL ZIP BASE64 " + case["label"], flush=True)
        members = read_members(raw)
        for name, data in members.items():
            path = folder / "original-members" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        print_diagnostics(case["label"], members)
        checked = bind_sources(case, members)
        row.update(ok=True, manifest_entries=len(members) - 1, source_members=checked)
    except Exception:
        row["error"] = traceback.format_exc()
        print(row["error"], flush=True)
    row["finished_at"] = datetime.now(timezone.utc).isoformat()
    save_json(folder / "retrieval.json", row)
    REPORT["retrievals"].append(row)
    save_report()
    print("ORIGINAL RETRIEVAL " + json.dumps(row, sort_keys=True), flush=True)

def run_auditor(label, arguments, timeout):
    remaining = int(DEADLINE - time.monotonic()) - 55
    row = {"label": label, "started_at": datetime.now(timezone.utc).isoformat()}
    if remaining < 15:
        row.update(exit=124, reason="Recovery time budget")
    else:
        args = [arg.replace("@out/", str(OUTPUT / "audits") + "/") for arg in arguments]
        print("BEGIN EXACT AUDITOR " + label, flush=True)
        process = subprocess.Popen([sys.executable, "-X", "utf8", "-I", *args], start_new_session=True)
        try:
            row["exit"] = process.wait(timeout=min(timeout, remaining))
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            row.update(exit=124, reason="Bounded original-audit timeout")
    row["finished_at"] = datetime.now(timezone.utc).isoformat()
    REPORT["auditors"].append(row)
    save_report()
    print("EXACT AUDITOR RESULT " + json.dumps(row, sort_keys=True), flush=True)

def observe_public():
    folder = OUTPUT / "public"
    folder.mkdir(parents=True, exist_ok=True)
    for label, url in REQUEST["public_urls"]:
        row = {"label": label, "url": url, "requested_at": datetime.now(timezone.utc).isoformat()}
        try:
            request = Request(url, headers={"User-Agent": "math-work-public-priority-observation/1.0"})
            try:
                response = urlopen(request, timeout=8)
            except HTTPError as error:
                response = error
            with response:
                raw = response.read()
                row.update(status=response.status, final_url=response.url, headers=dict(response.headers))
            (folder / (label + ".body")).write_bytes(raw)
            row.update(bytes=len(raw), sha256=sha256(raw))
            print("BEGIN PUBLIC BODY " + label + " " + sha256(raw), flush=True)
            print(raw.decode("utf-8", errors="replace"), flush=True)
            print("END PUBLIC BODY " + label, flush=True)
        except Exception:
            row["error"] = traceback.format_exc()
        row["finished_at"] = datetime.now(timezone.utc).isoformat()
        REPORT["public"].append(row)
        save_report()

try:
    bound = []
    for name, pin in REQUEST["source_files"].items():
        raw = (REPOSITORY / name).read_bytes()
        check_bytes(raw, pin)
        path = OUTPUT / "recovery-source" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        bound.append(name)
    REPORT["bound_recovery_files"] = bound
    for case in REQUEST["original_cases"]:
        retrieve(case)
    for label, args, timeout in REQUEST["audit_tasks"]:
        run_auditor(label, args, timeout)
    observe_public()
except Exception:
    REPORT["driver_error"] = traceback.format_exc()
    print(REPORT["driver_error"], flush=True)
finally:
    REPORT["finished_at"] = datetime.now(timezone.utc).isoformat()
    save_report()
    for name in ("run.py", "request.json"):
        path = OUTPUT / "recovery-source" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((HERE / name).read_bytes())
    manifest = "".join(
        sha256(path.read_bytes()) + "  " + path.relative_to(OUTPUT).as_posix() + "\n"
        for path in sorted(OUTPUT.rglob("*"))
        if path.is_file() and path != OUTPUT / "SHA256SUMS"
    )
    (OUTPUT / "SHA256SUMS").write_text(manifest, encoding="utf-8")
    print("RECOVERY SUMMARY " + json.dumps(REPORT, sort_keys=True), flush=True)
raise SystemExit(int(bool(REPORT.get("driver_error")) or
                     len(REPORT["retrievals"]) != len(REQUEST["original_cases"]) or
                     any(not row["ok"] for row in REPORT["retrievals"]) or
                     any(row["exit"] != 0 for row in REPORT["auditors"])))
