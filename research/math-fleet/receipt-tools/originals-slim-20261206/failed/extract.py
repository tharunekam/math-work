"""Read and extract three existing failed archives with immutable source bindings."""
import base64
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import traceback
from urllib.parse import quote
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "inputs.json").read_text())
REPO = CONFIG["repository"]
OUTPUT = Path(sys.argv[1]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)

def api(suffix, binary=False):
    data = subprocess.check_output(
        ["gh", "api", "--method", "GET", "repos/" + REPO + "/" + suffix],
        timeout=120,
    )
    return data if binary else json.loads(data)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def inspect(case):
    folder = OUTPUT / case["label"]
    folder.mkdir()
    descriptor = api("actions/artifacts/" + str(case["artifact"]))
    run = api("actions/runs/" + str(case["run"]))
    job = api("actions/jobs/" + str(case["job"]))
    write_json(folder / "original-artifact-metadata.json", descriptor)
    write_json(folder / "original-job-metadata.json", job)
    write_json(folder / "original-run-metadata.json", run)
    assert descriptor["id"] == case["artifact"]
    assert descriptor["digest"] == "sha256:" + case["archive_sha256"]
    assert descriptor["size_in_bytes"] == case["archive_bytes"]
    assert descriptor["workflow_run"]["id"] == run["id"] == case["run"]
    assert descriptor["workflow_run"]["head_sha"] == run["head_sha"] == case["head"]
    assert job["id"] == case["job"] and job["run_id"] == case["run"]
    assert job["status"] == "completed" and job["conclusion"] == "failure"

    raw = api("actions/artifacts/" + str(case["artifact"]) + "/zip", binary=True)
    assert len(raw) == case["archive_bytes"] and digest(raw) == case["archive_sha256"]
    (folder / "original.zip").write_bytes(raw)
    print("BEGIN ORIGINAL ZIP BASE64 " + case["label"] + " " + digest(raw), flush=True)
    encoded = base64.b64encode(raw).decode()
    for start in range(0, len(encoded), 4000):
        print(encoded[start:start+4000], flush=True)
    print("END ORIGINAL ZIP BASE64 " + case["label"], flush=True)
    members = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.testzip() is None
        for info in archive.infolist():
            if info.is_dir():
                continue
            name = info.filename
            parts = PurePosixPath(name)
            assert not parts.is_absolute() and ".." not in parts.parts and "\\" not in name
            assert name not in members
            members[name] = archive.read(info)
    manifest = {}
    for line in members["SHA256SUMS"].decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](?:\./)?(.+)", line)
        assert match and match[2] not in manifest and match[2] != "SHA256SUMS"
        manifest[match[2]] = match[1]
    assert set(manifest) == set(members) - {"SHA256SUMS"}
    for name, expected in manifest.items():
        assert digest(members[name]) == expected, name

    source = api("contents/" + quote(case["source_path"], safe="/") + "?ref=" + case["head"])
    assert source["encoding"] == "base64" and source["sha"] == case["source_blob"]
    public = base64.b64decode(source["content"])
    submission = members[case["archive_source"]]
    assert public == submission
    assert len(submission) == case["source_bytes"]
    assert digest(submission) == case["source_sha256"]
    assert git_blob(submission) == case["source_blob"]
    for name, data in members.items():
        target = folder / "extracted" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print("BEGIN ORIGINAL FAILURE " + case["label"], flush=True)
    print(json.dumps({
        "case": case["label"],
        "run": case["run"],
        "job": case["job"],
        "archive": case["artifact"],
        "archive_sha256": digest(raw),
        "archive_bytes": len(raw),
        "source_blob": git_blob(submission),
        "source_sha256": digest(submission),
        "verified_members": len(manifest),
        "files": sorted(members),
    }, indent=2), flush=True)
    for name, data in members.items():
        basename = PurePosixPath(name).name
        selected = (
            "verdict" in basename
            or "stdout" in basename
            or "stderr" in basename
            or basename in {"checker.log", "checker.exit", "command.txt", "lint.json", "lint.exit", "docker-resources.txt", "full-diagnostics.jsonl"}
        )
        if selected:
            print("BEGIN RAW FILE " + case["label"] + " " + name + " " + digest(data), flush=True)
            print(data.decode("utf-8"), end="", flush=True)
            print("\nEND RAW FILE", flush=True)
    print("END ORIGINAL FAILURE " + case["label"], flush=True)
    compiler = members["lean-version.txt"].decode().strip()
    assert "version 4.33.1" in compiler
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in compiler
    packages = dict(row.split("\t") for row in members["package-pins.tsv"].decode().splitlines())
    assert packages["mathlib"] == case["mathlib"]
    if case["label"] == "w405":
        binding = json.loads(members["inputs.json"])
        assert binding["worker"] == case["head"]
        assert binding["canonical"] == case["canonical"]
        assert binding["formal"] == case["formal"]
        assert binding["ancestry"] == case["ancestry"]
        assert binding["request"] == {"kind": "official", "sources": {"Solution": case["source_sha256"]}}
    else:
        binding = json.loads(members["binding.json"])
        assert binding["source_commit"] == case["head"]
        assert binding["canonical"] == case["canonical"]
        assert binding["formal"] == case["formal"]
        assert binding["mathlib"] == case["mathlib"]
        assert binding["canonical_blobs"] == case["canonical_blobs"]
        expected = binding["inputs"][case["target"]]
        assert expected == {"blob": case["source_blob"], "bytes": case["source_bytes"], "sha256": case["source_sha256"]}

    verdict = None
    if "verdict.json" in members:
        verdict = json.loads(members["verdict.json"])
        if "file" in verdict:
            assert verdict["file"] == case["target"]
    result = {
        **case,
        "archive_verification": "passed",
        "original_job_conclusion": job["conclusion"],
        "manifest_entries_checked": len(manifest),
        "compiler": compiler,
        "raw_member_sha256": {name: digest(data) for name, data in members.items()},
        "raw_verdict": verdict,
    }
    write_json(folder / "audit.json", result)
    return result

results = {}
for case in CONFIG["cases"]:
    try:
        results[case["label"]] = inspect(case)
    except Exception:
        details = traceback.format_exc()
        print(details, flush=True)
        (OUTPUT / (case["label"] + "-extraction-error.txt")).write_text(details)
        results[case["label"]] = {"archive_verification": "failed", "error": details}
write_json(OUTPUT / "summary.json", results)
raise SystemExit(int(any(row["archive_verification"] != "passed" for row in results.values())))
