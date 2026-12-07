"""Run the immutable original archive auditor with an exact baseline-file cache."""

import base64
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import resource
import sys
import tempfile
import time
import urllib.request


base = Path(__file__).resolve().parent
worker = base.parents[1] / "worker"
archive = base.parent / "canonical-47627080076/original.zip"
output = archive.parent / "strict-replay"
output.mkdir(exist_ok=True)
temporary = base / "temporary"
temporary.mkdir(exist_ok=True)
tempfile.tempdir = str(temporary)
os.environ["GIT_TERMINAL_PROMPT"] = "0"
resource.setrlimit(resource.RLIMIT_AS, (768 * 1024**2, 768 * 1024**2))


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


pinned = {
    "inspection/canonical_replay.py": "65ee2c88fbc8d789245ec7a25573a7ea85036fe6",
    "verification/replay_receipt.py": "2074cbee2c706a237916983104e1d063ad73819c",
    "formal-baseline.lean": "4290c8796c688fd84d87aa1e761ba39746f0e664",
}
for name, expected in pinned.items():
    assert git_blob((base / name).read_bytes()) == expected, name
assert not sys.flags.optimize
entry = json.loads((base / "entry.json").read_bytes())
metadata = json.loads((base / "github-metadata.json").read_bytes())
artifact, run, job = (metadata[key] for key in ("artifact", "run", "job"))
assert artifact["id"] == entry["artifact"]
assert artifact["workflow_run"]["id"] == entry["run"]
assert artifact["workflow_run"]["head_sha"] == entry["source"]
assert artifact["workflow_run"]["head_branch"] == "research/math-fleet/w51"
assert artifact["workflow_run"]["head_repository_id"] == 1481102258
assert run["id"] == entry["run"] and run["head_sha"] == entry["source"]
assert job["id"] == entry["job"] and job["run_id"] == entry["run"]
assert job["head_sha"] == entry["source"]
assert run["status"] == job["status"] == "completed"
assert run["conclusion"] == job["conclusion"] == "success"
raw = archive.read_bytes()
assert len(raw) == artifact["size_in_bytes"] == entry["bytes"]
assert "sha256:" + hashlib.sha256(raw).hexdigest() == artifact["digest"] == entry["digest"]

formal_url = (
    "https://api.github.com/repos/google-deepmind/formal-conjectures/contents/"
    "FormalConjectures/Other/Rule30.lean?ref=9097e2f90e66d2f6244209cb1c07f7120d17ec53"
)
baseline = (base / "formal-baseline.lean").read_bytes()
cached_response = json.dumps({
    "sha": git_blob(baseline),
    "content": base64.b64encode(baseline).decode(),
}).encode()


def cached_baseline(url, timeout=None):
    assert url == formal_url
    return BytesIO(cached_response)


urllib.request.urlopen = cached_baseline
os.chdir(worker)
sys.path.insert(0, str(base / "inspection"))
from canonical_replay import canonical

start = time.monotonic()
print("ORIGINAL_AUDIT_START", entry["run"], flush=True)
result = canonical(entry, archive, output)
assert result["passed"]
assert len(result["modules"]) == 142
assert all(item["passed"] and item["exit"] == 0 for item in result["modules"].values())
assert sum(item["declarations"] for item in result["modules"].values()) == 437
assert result["independent_numerical"] == result["hosted_numerical"]
assert len(result["independent_numerical"]["matched_receipts"]) == 16
receipt = {
    "status": "ORIGINAL_ARCHIVE_REPLAY_VERIFIED",
    "original_run": entry["run"],
    "original_job": entry["job"],
    "source_commit": entry["source"],
    "source_tree": result["source_tree"],
    "archive_sha256": hashlib.sha256(raw).hexdigest(),
    "archive_git_blob": git_blob(raw),
    "archive_bytes": len(raw),
    "command": [sys.executable, "-I", str(Path(__file__).resolve())],
    "workdir": str(worker),
    "auditor_git_blobs": pinned,
    "driver_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "baseline_transport": "Exact GitHub connector file snapshot supplied to the immutable auditor's single pinned baseline HTTP read",
    "source_transport": "Original native Git fetch, ls-tree and cat-file commands",
    "elapsed_s": round(time.monotonic() - start, 3),
    "verified_modules": 142,
    "verified_exports": 437,
    "independent_numerical_receipts": 16,
    "canonical_root": "OPEN",
}
(output / "native-replay-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print("ORIGINAL_AUDIT_COMPLETE", json.dumps(receipt, sort_keys=True), flush=True)
