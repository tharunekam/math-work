#!/usr/bin/env python3
"""Read two exact immutable Git ZIP files once; no archive parsing or code execution."""
import argparse
import hashlib
import json
import time
import urllib.request
from pathlib import Path

COMMIT = "e10e913b1b162199eee10e7114d22299d024d1c3"
PARENT = "2a048c05954cdeccdb11d03135a87e56d1d2f3b5"
PREFIX = "verification/e107-reduced-9538/session-941d/q3-q4-closeout"
PINS = [
    {"path": PREFIX + "/quadrant3/original-artifact.zip", "bytes": 24845669,
     "sha256": "e1b8b935ae3753322acffe9c75e8ce0c3656f62a2ea28db18c60482e5c42c6e2",
     "git_blob": "2815af300aade1f4d1ab7eb98e1e442a37da36c0", "quadrant": 3},
    {"path": PREFIX + "/quadrant4/original-artifact.zip", "bytes": 17720637,
     "sha256": "093ef2f3629f5738b8b05d4afd8036b03c389ffd2c625041397a66d26e842503",
     "git_blob": "5409101bd697ac8b35b0ed7e00da2f8d63529ac8", "quadrant": 4},
]
RECEIPT = {"path": PREFIX + "/archive/ARCHIVED.json", "bytes": 47890,
           "git_blob": "ca306c45464235e09284ad31db1699c19bd69405"}

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def check_metadata(data):
    need(data["repository"] == "tharunekam/math-work"
         and data["commit"] == COMMIT and data["parent"] == PARENT, "Scope differs")
    commit = data["commit_fields"]
    need(commit["sha"] == COMMIT and commit["parents"] == [PARENT], "Commit parent differs")
    desired = {pin["path"]: pin["git_blob"] for pin in PINS + [RECEIPT]}
    files = commit["files"]
    need(len(files) == 3 and len({entry["path"] for entry in files}) == 3,
         "Commit is not exactly three distinct file changes")
    need({entry["path"]: entry["sha"] for entry in files} == desired
         and all(entry["status"] == "added" for entry in files),
         "Exact three-addition diff differs")
    records = data["tree_records"]
    need(len(records) == 3, "Tree record count differs")
    by_path = {record["directory"] + "/" + record["entry"]["path"]: record
               for record in records}
    need(set(by_path) == set(desired), "Tree paths differ")
    for pin in PINS + [RECEIPT]:
        record = by_path[pin["path"]]
        entry = record["entry"]
        need(record["truncated"] is False, "Truncated tree")
        need(entry["mode"] == "100644" and entry["type"] == "blob"
             and entry["sha"] == pin["git_blob"] and entry["size"] == pin["bytes"],
             "Tree mode/type/size/blob differs")
    need(len(data["zip_pins"]) == 2, "ZIP input count differs")
    for pin in PINS:
        source = next(p for p in data["zip_pins"] if p["quadrant"] == pin["quadrant"])
        need(all(source[k] == pin[k] for k in pin), "Input ZIP pin differs")
        prior = data["reader_evidence"]["quadrant" + str(pin["quadrant"])]["archive"]
        need(all(prior[k] == pin[k] for k in ("bytes", "sha256", "git_blob")),
             "Original reader archive binding differs")
    return {"parent": PARENT, "tree": commit["tree"],
            "exact_three_added_files": files, "regular_blob_tree_records": records}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        raise RuntimeError("Immutable raw URL unexpectedly redirected")

def stream(pin):
    url = "https://raw.githubusercontent.com/tharunekam/math-work/" + COMMIT + "/" + pin["path"]
    request = urllib.request.Request(
        url, headers={"Accept-Encoding": "identity", "User-Agent": "E107DurabilityAudit941d"})
    opener = urllib.request.build_opener(NoRedirect())
    sha256 = hashlib.sha256()
    git_sha1 = hashlib.sha1(b"blob " + str(pin["bytes"]).encode() + bytes([0]))
    total = 0
    started = time.monotonic()
    with opener.open(request, timeout=120) as response:
        need(response.status == 200 and response.geturl() == url, "Raw response identity differs")
        advertised = response.headers.get("Content-Length")
        if advertised is not None:
            need(int(advertised) == pin["bytes"], "Content-Length differs")
        while True:
            chunk = response.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            need(total <= pin["bytes"], "Stream exceeds exact size")
            sha256.update(chunk)
            git_sha1.update(chunk)
    observed = {"bytes": total, "sha256": sha256.hexdigest(), "git_blob": git_sha1.hexdigest()}
    need(all(observed[k] == pin[k] for k in observed), "Complete ZIP byte identity differs")
    return {"path": pin["path"], "quadrant": pin["quadrant"], "url": url,
            **observed, "http_status": 200, "content_length": advertised,
            "elapsed_seconds": time.monotonic() - started, "chunk_bytes": 1024 * 1024,
            "zip_bytes_stored_locally": 0, "read_passes": 1}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata", required=True)
    args = parser.parse_args()
    metadata_bytes = Path(args.metadata).read_bytes()
    metadata = json.loads(metadata_bytes)
    commit_result = check_metadata(metadata)
    streams = [stream(pin) for pin in PINS]
    result = {
        "status": "PASS_EXACT_IMMUTABLE_GIT_ZIP_STREAM_READBACK",
        "session_id": "sess-20261214-0559-941d",
        "commit": COMMIT, "metadata_sha256": hashlib.sha256(metadata_bytes).hexdigest(),
        "commit_diff_and_tree": commit_result, "streams": streams,
        "total_zip_bytes": sum(item["bytes"] for item in streams),
        "archive_extraction": False, "archive_code_execution": False,
        "new_lean_or_kernel_execution": False, "original_reader_rerun": False,
        "proof_acceptance": "Unchanged original-reader reports; this is data durability only.",
        "receipt_scope": "Receipt tree size/blob checked; root's prior receipt SHA256 readback is separate.",
    }
    print(json.dumps(result, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
