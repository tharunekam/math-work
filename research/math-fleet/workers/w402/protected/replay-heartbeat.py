"""Replay the recorded W402 heartbeat through the immutable original Python planner."""
from pathlib import Path
import argparse
import base64
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from urllib.request import Request, urlopen

REPO = "tharunekam/math-work"
PLANNER_BLOB = "542477b7681c3b2c082689038e4fd6d59bc5a66b"

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def snapshot(path, commit, expected_blob):
    request = Request(
        "https://api.github.com/repos/" + REPO + "/contents/" + path + "?ref=" + commit,
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "User-Agent": "w402-original-heartbeat-replay"})
    with urlopen(request, timeout=40) as response:
        info = json.load(response)
    if not info.get("content") or info.get("encoding") != "base64":
        request = Request(
            "https://api.github.com/repos/" + REPO + "/git/blobs/" + info["sha"],
            headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                     "Accept": "application/vnd.github+json",
                     "User-Agent": "w402-original-heartbeat-replay"})
        with urlopen(request, timeout=40) as response:
            info = json.load(response)
    raw = base64.b64decode(info["content"])
    assert git_blob(raw) == info["sha"] == expected_blob
    return raw

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("record", type=Path)
    parser.add_argument("planner", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    record = json.loads(args.record.read_bytes())
    assert git_blob(args.planner.read_bytes()) == PLANNER_BLOB
    args.output.mkdir(parents=True, exist_ok=True)
    before = snapshot("research/agent-operations/CONTROL.json",
                      record["base"], record["old_blob"])
    legacy = snapshot("research/math-fleet/CONTROL.json",
                      record["legacy_head"], record["legacy_blob"])
    after = snapshot("research/agent-operations/CONTROL.json",
                     record["control"], record["new_blob"])
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        (root / "before.json").write_bytes(before)
        (root / "legacy.json").write_bytes(legacy)
        (root / "action.json").write_text(json.dumps(record["action"]))
        command = [
            sys.executable, str(args.planner.resolve()),
            "--state", str(root / "before.json"), "--head", record["base"],
            "--blob", record["old_blob"],
            "--legacy-state", str(root / "legacy.json"),
            "--legacy-head", record["legacy_head"], "--legacy-blob", record["legacy_blob"],
            "--action", str(root / "action.json")]
        checked = subprocess.run(command, capture_output=True, timeout=60)
    (args.output / "raw.stdout").write_bytes(checked.stdout)
    (args.output / "raw.stderr").write_bytes(checked.stderr)
    assert checked.returncode == 0, checked.stderr.decode(errors="replace")
    original = json.loads(checked.stdout)
    assert original["changed"] is True and original["status"] == "heartbeat"
    assert original["expected_head"] == record["base"]
    assert original["expected_blob"] == record["old_blob"]
    assert original["legacy_head"] == record["legacy_head"]
    assert original["new_blob"] == record["new_blob"]
    assert original["content"].encode() == after
    receipt = dict(command=command, exit=checked.returncode, passed=True,
                   planner_blob=PLANNER_BLOB, control=record["control"],
                   old_blob=record["old_blob"], original_new_blob=original["new_blob"],
                   current_action=record["action"],
                   stdout_sha256=hashlib.sha256(checked.stdout).hexdigest(),
                   stderr_sha256=hashlib.sha256(checked.stderr).hexdigest(),
                   byte_identical=True)
    (args.output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt), flush=True)

if __name__ == "__main__":
    main()
