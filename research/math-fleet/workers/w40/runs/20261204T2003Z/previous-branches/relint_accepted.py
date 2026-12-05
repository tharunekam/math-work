"""Check the accepted PR bytes and their prerequisites against the pinned canonical linter."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import urllib.parse
import urllib.request

index = json.loads(Path(sys.argv[1]).resolve().read_text())
audit = json.loads(Path(sys.argv[2]).resolve().read_text())
checkout = Path(sys.argv[3]).resolve()
report_path = Path(sys.argv[4]).resolve()
os.chdir(checkout)

def git(*args):
    return subprocess.check_output(["git", *args])

def request(url, authenticated=False):
    headers = {"User-Agent": "math-work-previous-branch-verifier"}
    if authenticated:
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    failure = None
    for attempt in range(4):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=30) as response:
                return response.read()
        except OSError as ex:
            failure = ex
            time.sleep(2 ** attempt)
    raise RuntimeError(str(failure))

def materialize(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)

base = git("rev-parse", "HEAD").decode().strip()
if base != audit["upstream"]:
    raise ValueError("canonical base mismatch")
entries = []
for item in index["pull_requests"]:
    pr, head = item["pr"], item["submitted_head"]
    path, prerequisite = item["source_path"], item["prerequisite"]
    repo = item["observed_pr"]["repository"]
    evidence = {"pr": pr, "head": head, "path": path, "prerequisite": prerequisite}
    try:
        source = request("https://raw.githubusercontent.com/" + repo + "/" + head + "/" + urllib.parse.quote(path))
        digest = hashlib.sha256(source).hexdigest()
        git_blob = hashlib.sha1(b"blob " + str(len(source)).encode() + bytes([0]) + source).hexdigest()
        if [len(source), digest, git_blob] != [item["source"]["bytes"], item["source"]["sha256"], item["source"]["git_blob"]]:
            raise ValueError("submitted source does not match original accepted source")
        evidence["source_sha256"] = digest
        original_meta = json.loads(request("https://api.github.com/repos/" + repo + "/contents/" + urllib.parse.quote(prerequisite) + "?ref=" + head, True))
        current_blob = git("rev-parse", "HEAD:" + prerequisite).decode().strip()
        evidence.update(original_prerequisite_blob=original_meta["sha"], current_prerequisite_blob=current_blob,
                        prerequisite_unchanged=current_blob == original_meta["sha"])
        if subprocess.run(["git", "cat-file", "-e", "HEAD:" + path], capture_output=True).returncode == 0:
            evidence["canonical_path_present"] = True
        else:
            evidence["canonical_path_present"] = False
        materialize(prerequisite, git("show", "HEAD:" + prerequisite))
        materialize(path, source)
        command = [sys.executable, "-I", "tools/lint.py", path, "data/catalog.json", "--id-cache", "/tmp/w40-prior-lint-ids"]
        lint = subprocess.run(command, capture_output=True, text=True, timeout=180)
        try:
            result = json.loads(lint.stdout)
        except ValueError as ex:
            raise ValueError("linter emitted no JSON: " + (lint.stderr or lint.stdout)[-700:]) from ex
        evidence.update(lint_exit=lint.returncode, lint=result, target_unchanged=result.get("theorem") == item["checked_target"])
        evidence["policy_hold"] = next(row for row in audit["rows"] if row["pr"] == pr)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, KeyError) as ex:
        evidence["inspection_error"] = str(ex)[:800]
    entries.append(evidence)
    print("PR", pr, "lint", evidence.get("lint_exit"), "same prerequisite", evidence.get("prerequisite_unchanged"), flush=True)
    Path(path).unlink(missing_ok=True)
report = {"base": base, "tree": git("rev-parse", "HEAD^{tree}").decode().strip(), "trusted_linter_blob": git("rev-parse", "HEAD:tools/lint.py").decode().strip(),
          "original_upstream_accepted": len(entries), "current_lint_pass": sum(e.get("lint_exit") == 0 for e in entries),
          "unchanged_prerequisites": sum(e.get("prerequisite_unchanged") is True for e in entries),
          "unchanged_targets": sum(e.get("target_unchanged") is True for e in entries),
          "inspection_errors": sum("inspection_error" in e for e in entries), "entries": entries}
raw = json.dumps(report, sort_keys=True, separators=(",", ":")).encode()
report_path.write_bytes(raw)
for i in range(0, len(raw), 7500):
    print("W40_PRIOR_LINT_%03d=" % (i//7500) + base64.b64encode(raw[i:i+7500]).decode())
print("W40_PRIOR_LINT_SHA256=" + hashlib.sha256(raw).hexdigest())
if report["inspection_errors"]:
    sys.exit(2)
