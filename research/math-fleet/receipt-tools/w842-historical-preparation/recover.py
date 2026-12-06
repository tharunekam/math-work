"""Bind historical proof sources and expose original native diagnostics."""
import base64
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import traceback
from urllib.request import Request, urlopen
import zipfile

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "bindings.json").read_bytes())
OUTPUT = Path(os.environ["RECOVERY_OUTPUT"]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)

def sha256(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args]).decode().strip()

def fetch_original(case):
    label = case["label"]
    output = OUTPUT / label
    output.mkdir(exist_ok=True)
    request = Request(case["archive_url"], headers={"User-Agent":"math-work-historical-proof-diagnostics"})
    with urlopen(request, timeout=45) as response:
        raw = response.read()
    assert len(raw) == case["archive_bytes"] and sha256(raw) == case["archive_sha256"]
    (output / "original.zip").write_bytes(raw)
    print("BEGIN ORIGINAL ZIP BASE64 w842-" + label + " " + sha256(raw), flush=True)
    encoded = base64.b64encode(raw).decode("ascii")
    for start in range(0, len(encoded), 4000):
        print(encoded[start:start+4000], flush=True)
    print("END ORIGINAL ZIP BASE64 w842-" + label, flush=True)
    members = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.testzip() is None
        for entry in archive.infolist():
            if entry.is_dir():
                continue
            name = entry.filename
            parts = PurePosixPath(name)
            assert name not in members and not parts.is_absolute() and ".." not in parts.parts and "\\" not in name
            members[name] = archive.read(entry)
    checks = {}
    for line in members["SHA256SUMS"].decode().splitlines():
        row = re.fullmatch(r"([0-9a-f]{64}) [ *](?:\./)?(.+)", line)
        assert row and row[2] not in checks
        checks[row[2]] = row[1]
    assert set(checks) == set(members) - {"SHA256SUMS"}
    assert all(sha256(members[name]) == expected for name, expected in checks.items())
    for name, body in sorted(members.items()):
        target = output / "members" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(body)
        base = PurePosixPath(name).name
        if name.startswith("modules/") or name.endswith((".jsonl", ".stderr", ".stdout", ".log")) or any(s in base for s in ("verdict", "module-results", "summary", "fresh-audit", "command", "checker.exit")):
            if base == "cache.log":
                continue
            print("BEGIN ORIGINAL DIAGNOSTIC w842-" + label + " " + name + " " + sha256(body), flush=True)
            print(body.decode("utf-8",errors="replace"),end="",flush=True)
            print("\nEND ORIGINAL DIAGNOSTIC w842-" + label + " " + name,flush=True)
    if "module-results.json" in members:
        state = json.loads(members["module-results.json"])
        for category in ("failed", "blocked"):
            matches = {name:row for name,row in state.items() if row.get("status") == category}
            print("ORIGINAL " + label + " " + category.upper() + " MODULES " + json.dumps(matches, sort_keys=True), flush=True)
    save(output/"retrieval.json", {"run": case["run"], "job": case["job"], "artifact": case["artifact"],
         "archive_sha256": sha256(raw), "archive_git_blob": blob(raw), "archive_bytes": len(raw),
         "verified_payloads": len(checks), "finished_at":datetime.now(timezone.utc).isoformat()})

def prepare(case):
    label = case["label"]
    work = Path.cwd()
    evidence, canonical, formal = (work / name for name in ("evidence", "canonical", "formal"))
    event = os.environ["GITHUB_SHA"]
    historical = git(evidence, "rev-parse", "HEAD")
    assert git(Path(os.environ["GITHUB_WORKSPACE"]) / "recovery", "rev-parse", "HEAD") == event
    assert historical == case["head"]
    assert event != historical
    manifest_raw = (evidence / case["request_path"]).read_bytes()
    binder = evidence / case["prepare_path"]
    source = binder.read_bytes()
    assert len(source)==case["prepare_bytes"] and sha256(source)==case["prepare_sha256"] and blob(source)==case["prepare_blob"]
    assert len(manifest_raw)==case["request_bytes"] and sha256(manifest_raw)==case["request_sha256"] and blob(manifest_raw)==case["request_blob"]
    assert git(evidence,"rev-parse","HEAD:"+case["prepare_path"])==case["prepare_blob"]
    assert git(evidence,"rev-parse","HEAD:"+case["request_path"])==case["request_blob"]
    manifest = json.loads(manifest_raw)
    assert git(canonical,"rev-parse","HEAD") == manifest["canonical"]
    assert git(formal,"rev-parse","HEAD") == os.environ["FORMAL"]
    (work/"result").mkdir(exist_ok=True)
    output = OUTPUT / label
    output.mkdir(exist_ok=True)
    binding = {"recovery_event_sha":event,"historical_source_sha":historical,
               "original_run":case["run"],"original_job":case["job"],
               "prepare_blob":blob(source),"manifest_blob":blob(manifest_raw)}
    save(output/"execution-binding.json",binding)
    env = dict(os.environ, RECOVERY_EVENT_SHA=event, GITHUB_SHA=historical)
    command = [sys.executable,"-X","utf8","-I",str(binder)]
    print("ORIGINAL BINDER " + json.dumps({"cwd":str(work),"argv":command,**binding},sort_keys=True),flush=True)
    proc = subprocess.run(command, cwd=work, env=env, capture_output=True, timeout=150)
    for name,body in (("stdout",proc.stdout),("stderr",proc.stderr)):
        (output/("prepare."+name)).write_bytes(body)
        print(body.decode("utf-8",errors="replace"),end="",flush=True)
    (output/"prepare.exit").write_text(str(proc.returncode)+"\n")
    assert proc.returncode==0
    input_name = "inputs.json" if label=="upper" else "input.json"
    new_binding = (work/"result"/input_name).read_bytes()
    assert json.loads(new_binding)["worker"] == historical
    assert new_binding == (output/"members"/input_name).read_bytes(), "Original binding bytes"
    (output/"reproduced-input.json").write_bytes(new_binding)
    reproduced_paths = {path.relative_to(work/"result").as_posix() for path in (work/"result"/"sources").rglob("*") if path.is_file()}
    original_paths = {path.relative_to(output/"members").as_posix() for path in (output/"members"/"sources").rglob("*") if path.is_file()}
    assert reproduced_paths == original_paths and reproduced_paths, "Complete original source-member set"
    expected_count = case["source_files"] + (0 if label == "upper" else 1)
    assert len(reproduced_paths) == expected_count, "Original source count including fresh Audit.lean"
    sources=[]
    for path in sorted((work/"result"/"sources").rglob("*")):
        if not path.is_file():
            continue
        relative=path.relative_to(work/"result").as_posix()
        body=path.read_bytes()
        assert body == (output/"members"/relative).read_bytes(), relative
        sources.append({"path":relative,"git_blob":blob(body),"sha256":sha256(body),"bytes":len(body)})
    binding.update(ok=True,exact_source_files=sources,original_input_sha256=sha256(new_binding),
                   source_manifest_sha256=sha256(manifest_raw),native_proof_invocations=0)
    save(output/"binding-audit.json",binding)
    print("VERIFIED HISTORICAL ARCHIVE BINDING " + json.dumps(binding,sort_keys=True),flush=True)

if sys.argv[1]=="fetch":
    failures=[]
    for label in ("77","21","upper"):
        try:
            fetch_original(PINS["original_cases"][label])
        except Exception:
            failures.append(label)
            message=traceback.format_exc()
            (OUTPUT/(label+"-retrieval-error.txt")).write_text(message)
            print(message,flush=True)
    raise SystemExit(bool(failures))
elif sys.argv[1]=="prepare":
    label=sys.argv[2]
    assert label in ("77","21","upper")
    prepare(PINS["original_cases"][label])
else:
    raise ValueError("Unknown mode")
