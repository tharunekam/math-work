"""Read-only replay of explicitly pinned W51 and W382 fleet planner transactions."""
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import quote
import base64
import hashlib
import json
import os
import subprocess
import sys

PLANNER = "542477b7681c3b2c082689038e4fd6d59bc5a66b"
MODERN = "research/agent-operations/CONTROL.json"
LEGACY = "research/math-fleet/CONTROL.json"


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def api(route):
    return json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + route]))


def pinned(commit, path, digest):
    item = api("contents/" + quote(path, safe="/") + "?ref=" + commit)
    assert item["type"] == "file" and item["sha"] == digest
    if item.get("encoding") != "base64" or not item.get("content"):
        item = api("git/blobs/" + digest)
    assert item["encoding"] == "base64" and item["sha"] == digest
    data = base64.b64decode(item["content"])
    assert blob(data) == digest
    return data


def main(manifest, destination):
    destination.mkdir(parents=True, exist_ok=True)
    results = []
    for item in json.loads(manifest.read_text()):
        worker = item["worker"]
        source = json.loads(pinned(item["receipt_commit"], item["receipt_path"], item["receipt_blob"]))
        if worker == "w51":
            assert source["run_id"] == "w51-rule30-20261205t0806z" and source["generation"] == 5
            plan = source["pending_original_source_replay"]
            assert source["planner_blob"] == PLANNER == plan["planner_blob"]
            action = plan["action"]
            before, old = plan["modern_commit"], plan["modern_blob"]
            legacy, legacy_blob = plan["legacy_commit"], plan["legacy_blob"]
            after, expected = source["commit"], source["new_blob"]
            planner_at, expiry = source["main"], source["expires_at"]
            assert plan["expected_content_blob"] == expected and action["now"] == source["now"]
        else:
            assert worker == "w382" and item["receipt_commit"] == "a737c6ec662278bbe9640f09ad429f7299d8d34b"
            assert item["receipt_blob"] == "ccd67bc4562d9ffefc452d6890a349541666e426"
            assert source["after"] == "b57207e65817f5bca341cd367266fa7ea4a7f572"
            assert source["old_blob"] == "222419e49c056927834101536e04c746e23e38a1"
            assert source["new_blob"] == "bf0d7add39df88be8f407c851a16027843dff4f4"
            assert source["planner_blob"] == PLANNER
            before, old = source["before"], source["old_blob"]
            after, expected = source["after"], source["new_blob"]
            legacy, legacy_blob = source["legacy_head"], source["legacy_blob"]
            planner_at, expiry = source["planner_head"], source["result"]["expires_at"]
            action = source["action"]
            assert action["run_id"] == "w382-erdos142-interval90" and action["generation"] == 2
        assert action["op"] == "heartbeat" and action["track"] == "lefttosolve"
        ptr = action["checkpoint"]
        pinned(ptr["commit"], ptr["path"], source["checkpoint_blob"])
        modern_bytes = pinned(before, MODERN, old)
        legacy_bytes = pinned(legacy, LEGACY, legacy_blob)
        output_bytes = pinned(after, MODERN, expected)
        code = pinned(planner_at, "tools/agent_claims.py", PLANNER)
        parent = api("git/commits/" + after)
        assert [p["sha"] for p in parent["parents"]] == [before]
        with TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "planner.py").write_bytes(code)
            (work / "modern.json").write_bytes(modern_bytes)
            (work / "legacy.json").write_bytes(legacy_bytes)
            (work / "action.json").write_text(json.dumps(action) + "\n")
            cmd = [sys.executable, "-I", "planner.py", "--state", "modern.json", "--head", before,
                   "--blob", old, "--legacy-state", "legacy.json", "--legacy-head", legacy,
                   "--legacy-blob", legacy_blob, "--action", "action.json"]
            proc = subprocess.run(cmd, cwd=work, capture_output=True)
        lane = destination / after[:12]
        lane.mkdir()
        (lane / "stdout.json").write_bytes(proc.stdout)
        (lane / "stderr").write_bytes(proc.stderr)
        assert proc.returncode == 0 and not proc.stderr
        actual = json.loads(proc.stdout)
        assert actual["status"] == "heartbeat" and actual["changed"] is True
        assert actual["content"].encode() == output_bytes and actual["new_blob"] == expected
        assert actual["expected_head"] == before and actual["expected_blob"] == old
        assert actual["legacy_head"] == legacy and actual["expires_at"] == expiry
        assert actual["revision"] == source["revision"] and actual["checkpoint"] == action["checkpoint"]
        results.append({"worker": worker, "registry_commit": after, "old_blob": old, "new_blob": expected,
                        "legacy_head": legacy, "legacy_blob": legacy_blob, "planner_blob": PLANNER,
                        "checkpoint": ptr, "command": cmd, "exit": proc.returncode, "bytes_matched": len(output_bytes),
                        "output_sha256": hashlib.sha256(output_bytes).hexdigest(),
                        "stdout_sha256": hashlib.sha256(proc.stdout).hexdigest(),
                        "workflow_source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"]})
        print("ORIGINAL_PLANNER_REPLAY " + json.dumps(results[-1], sort_keys=True), flush=True)
        (destination / "receipts.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]).resolve())
