"""Bind a w02 request to exact objects from the push commit. No project code is imported."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REQUEST = "research/math-fleet/workers/w02/verifier/request.json"
RUNS = "research/math-fleet/workers/w02/runs/"
PROOF = re.compile(r"proofs/[A-Za-z0-9_.'-]+\.lean")

def git(*args):
    return subprocess.check_output(["git", *args])

def require(condition, message):
    if not condition:
        raise ValueError(message)

def regular_file(commit, path):
    listing = git("ls-tree", "-z", commit, "--", path).rstrip(b"\0")
    metadata, _, actual_path = listing.partition(b"\t")
    fields = metadata.split()
    require(len(fields) == 3 and fields[:2] == [b"100644", b"blob"]
            and actual_path == path.encode(), f"Expected an ordinary committed file at {path}")
    return fields[2].decode(), git("cat-file", "blob", fields[2].decode())

def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def main():
    evidence = Path(sys.argv[1])
    commit = os.environ["GITHUB_SHA"]
    require(re.fullmatch(r"[0-9a-f]{40}", commit) and git("rev-parse", "HEAD").decode().strip() == commit,
            "Checked-out HEAD differs from the immutable push")
    request_blob, raw = regular_file(commit, REQUEST)
    (evidence / "request.json").write_bytes(raw)
    req = json.loads(raw)
    require(isinstance(req, dict) and set(req) == {"path", "source_path", "sha256"}, "Unexpected request fields")
    path, source, digest = req["path"], req["source_path"], req["sha256"]
    require(isinstance(path, str) and PROOF.fullmatch(path), "Expected proofs/<exact-id>.lean")
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest), "Invalid SHA-256")
    require(isinstance(source, str) and source.startswith(RUNS), "Source must belong to a w02 run")
    components = source.removeprefix(RUNS).split("/")
    require(len(components) >= 3 and "/".join(components[-2:]) == path, "Source must end in the exact proof path")
    require(all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", x) for x in components[:-2]),
            "Invalid run directory or source path")
    blob, proof = regular_file(commit, source)
    require(hashlib.sha256(proof).hexdigest() == digest, "Proof bytes differ from request SHA-256")
    (evidence / "candidate.lean").write_bytes(proof)
    write_json(evidence / "source.json", {"repository": "tharunekam/math-work", "commit": commit,
               "request_path": REQUEST, "request_blob": request_blob, "source_path": source,
               "file": path, "sha256": digest, "git_blob": blob, "bytes": len(proof)})

if __name__ == "__main__":
    main()
