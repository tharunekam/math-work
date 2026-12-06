"""Extract the exact original 432-palette native diagnostic archive."""
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
import base64
import hashlib
import io
import json
import re
import shutil
import sys
import traceback
import urllib.request
import zipfile

REQUEST = Path(sys.argv[1])
OUTPUT = Path(sys.argv[2])
OUTPUT.mkdir(parents=True, exist_ok=True)
PINS = json.loads(REQUEST.read_bytes())
CASE = PINS["case"]
REPORT = {"ok": False, "kind": "original diagnostic extraction", "started_at": datetime.now(timezone.utc).isoformat(), "pins": PINS}
def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
try:
    request = urllib.request.Request(CASE["url"], headers={"User-Agent": "original-native-diagnostic-retention"})
    with urllib.request.urlopen(request, timeout=60) as response:
        raw = response.read()
        REPORT["http_status"] = response.status
    assert len(raw) == CASE["bytes"], "original archive size"
    assert hashlib.sha256(raw).hexdigest() == CASE["sha256"], "original archive digest"
    (OUTPUT / "original.zip").write_bytes(raw)
    print("BEGIN ORIGINAL ZIP BASE64 " + CASE["label"] + " " + CASE["sha256"], flush=True)
    print(base64.b64encode(raw).decode("ascii"), flush=True)
    print("END ORIGINAL ZIP BASE64 " + CASE["label"], flush=True)
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.testzip() is None, "CRC"
        members = {}
        for item in archive.infolist():
            if item.is_dir():
                continue
            name = item.filename
            parts = PurePosixPath(name)
            assert not parts.is_absolute() and ".." not in parts.parts and "\\" not in name
            assert name not in members, "duplicate archive member"
            members[name] = archive.read(item)
    listed = set()
    for line in members["SHA256SUMS"].decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (?:\./)?(.+)", line)
        assert match, line
        expected, name = match.groups()
        assert name not in listed and name in members
        assert hashlib.sha256(members[name]).hexdigest() == expected, name
        listed.add(name)
    assert listed == set(members) - {"SHA256SUMS"}, "manifest coverage"
    destination = OUTPUT / "original-members"
    for name, data in members.items():
        target = destination.joinpath(*PurePosixPath(name).parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    actual_input = json.loads(members["input.json"])
    assert actual_input == {"worker": PINS["source_commit"], **PINS["source_request"]}, "source request"
    checked_sources = []
    for module in PINS["source_request"]["modules"]:
        data = members["sources/" + module["name"] + ".lean"]
        assert len(data) == module["bytes"], module["name"]
        assert hashlib.sha256(data).hexdigest() == module["sha256"], module["name"]
        assert git_blob(data) == module["blob"], module["name"]
        checked_sources.append(module["name"])
    assert PINS["compiler"] in members["lean-version.txt"].decode()
    assert ("mathlib\t" + PINS["mathlib"]) in members["package-pins.tsv"].decode().splitlines()
    state = json.loads(members.get("module-results.json", b"{}"))
    failed = {name: row for name, row in state.items() if row.get("status") == "failed"}
    blocked = {name: row for name, row in state.items() if row.get("status") == "blocked"}
    passed = [name for name, row in state.items() if row.get("status") == "passed"]
    print("FAILED MODULES " + json.dumps(failed, sort_keys=True), flush=True)
    print("BLOCKED MODULES " + json.dumps(blocked, sort_keys=True), flush=True)
    print("PASSED MODULE COUNT " + str(len(passed)), flush=True)
    for name, data in members.items():
        if name.startswith("modules/") or name in ("fresh-audit.txt", "verdict.json", "ancestor-build.log", "module-results.json"):
            print("BEGIN ORIGINAL DIAGNOSTIC " + name, flush=True)
            print(data.decode("utf-8", errors="replace"), end="", flush=True)
            print("\nEND ORIGINAL DIAGNOSTIC " + name, flush=True)
    REPORT.update(ok=True, archive_sha256=hashlib.sha256(raw).hexdigest(), archive_git_blob=git_blob(raw),
                  manifest_entries=len(listed), checked_sources=checked_sources, failed=failed, blocked=blocked,
                  passed=passed, native_proof_invocations=0)
except Exception:
    REPORT["error"] = traceback.format_exc()
    print(REPORT["error"], flush=True)
finally:
    REPORT["finished_at"] = datetime.now(timezone.utc).isoformat()
    (OUTPUT / "extraction.json").write_text(json.dumps(REPORT, indent=2) + "\n", encoding="utf-8")
    source = OUTPUT / "recovery-source"
    source.mkdir(exist_ok=True)
    shutil.copyfile(__file__, source / "diagnose.py")
    shutil.copyfile(REQUEST, source / "request.json")
    (OUTPUT / "SHA256SUMS").write_text("".join(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + str(path.relative_to(OUTPUT)).replace("\\", "/") + "\n" for path in sorted(OUTPUT.rglob("*")) if path.is_file() and path != OUTPUT / "SHA256SUMS"), encoding="utf-8")
    print("DIAGNOSTIC EXTRACTION " + json.dumps(REPORT, sort_keys=True), flush=True)
raise SystemExit(0 if REPORT["ok"] else 1)
