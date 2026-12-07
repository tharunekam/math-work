"""Authenticate the original failed sponsor run, including all seven genuine planner outputs."""
import base64
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import zipfile

study = Path(__file__).resolve().parent
repo = "tharunekam/math-work"
artifact = 16081068064
expected = "870d916c47be2ad372d7bc2bae259fcbae849759564b9680078f9e78c7fd8f43"
expected_bytes = 5485544
original_source = "a86c3fe81d03397cc5e08e8b1e4e182771f9c299"
worker_log = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


raw = subprocess.check_output(["gh", "api", f"repos/{repo}/actions/artifacts/{artifact}/zip"])
assert len(raw) == expected_bytes and sha(raw) == expected
observed = json.loads(worker_log.read_text())
with zipfile.ZipFile(io.BytesIO(raw)) as archive:
    assert archive.testzip() is None
    names = archive.namelist()
    assert len(names) == len(set(names))
    root = next(s[:-len("checker.json")] for s in names if s == "checker.json" or s.endswith("/checker.json"))
    def member(path):
        return archive.read(root + path)
    result = json.loads(member("checker.json"))
    assert result["source"] == original_source and "4.35.0" in result["lean"]
    assert member("version.txt").decode().strip() == result["lean"]
    accepted = []
    failed = []
    blocked = []
    for r in result["records"]:
        name = r["module"]
        lean = member(name + ".lean")
        assert sha(lean) == r["source_sha256"] and git_blob(lean) == r["source_blob"]
        if "skipped_for_failed_prerequisite" in r:
            assert not r["passed"] and r["skipped_for_failed_prerequisite"]
            blocked.append(name)
            continue
        stdout = member(name + ".stdout")
        stderr = member(name + ".stderr")
        assert sha(stdout) == r["stdout_sha256"] and sha(stderr) == r["stderr_sha256"]
        if r["olean_bytes"]:
            obj = member(name + ".olean")
            assert len(obj) == r["olean_bytes"] and sha(obj) == r["olean_sha256"]
        if r["passed"]:
            assert r["exit"] == 0 and not r["diagnostics"] and not stderr and r["olean_bytes"] > 0
            accepted.append(name)
        else:
            failed.append(name)
        if name.startswith("W51"):
            print("W51_SHORT_ORIGINAL_RECORD", name, json.dumps(r, sort_keys=True), flush=True)
            print("W51_SHORT_ORIGINAL_STDOUT", name, stdout.hex(), flush=True)
            print("W51_SHORT_ORIGINAL_STDERR", name, stderr.hex(), flush=True)
    assert len(accepted) == 10 and all(n.startswith("Ruliology/") for n in accepted)
    assert sorted(failed) == ["W51SponsorStripTorus", "W51SponsorStripWarmup", "W51SponsorStripWidth"]
    replay = json.loads(member("planner/receipts.json"))
    assert len(replay) == 7 and replay == observed
    for report in replay:
        prefix = report["registry_commit"][:12]
        stdout = member("planner/" + prefix + "/stdout.json")
        stderr = member("planner/" + prefix + "/stderr")
        assert not stderr and sha(stdout) == report["stdout_sha256"]
        proposal = json.loads(stdout)["content"].encode()
        assert len(proposal) == report["bytes_matched"]
        assert sha(proposal) == report["output_sha256"] and git_blob(proposal) == report["new_blob"]
    hashes = [{"name": i.filename, "bytes": i.file_size, "sha256": sha(archive.read(i))}
              for i in archive.infolist() if not i.is_dir()]

# Git data uploads create a content-addressed blob. The W51 owner later binds it to its guarded branch.
blob = git_blob(raw)
body = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}).encode()
response = subprocess.check_output(["gh", "api", "--method", "POST", f"repos/{repo}/git/blobs",
                                    "--input", "-"], input=body)
assert json.loads(response)["sha"] == blob
receipt = {
    "original_run": 47792224019, "original_job": 146537042804, "source": original_source,
    "artifact": artifact, "sha256": expected, "bytes": len(raw), "git_blob": blob,
    "accepted_sponsor_modules": accepted, "failed_worker_modules": failed,
    "blocked_worker_modules": blocked, "original_kernel_conclusion": "failure",
    "replayed_python_documents": replay, "members": hashes,
}
(out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print("W51_SHORT_ARCHIVE_BLOB", blob, expected, len(raw), len(hashes), flush=True)
