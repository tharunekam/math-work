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


def pinned(commit,path,digest):
    import time, urllib.request
    url="https://raw.githubusercontent.com/tharunekam/math-work/"+commit+"/"+quote(path,safe="/")
    cache=Path("tmp/planner-cache")/digest
    cache.parent.mkdir(parents=True,exist_ok=True)
    if cache.exists():
        data=cache.read_bytes()
    else:
        for n in range(4):
            try:
                with urllib.request.urlopen(url,timeout=50) as s: data=s.read()
                break
            except Exception:
                if n==3:raise
                time.sleep(n+1)
        cache.write_bytes(data)
    assert blob(data)==digest,(commit,path)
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
            assert worker == "w382"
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
        assert {"bf3b5d1e5d94f1f90cee3577284337b9629cb740":["8aee8e352c0226c931881ca9609b3e8232fe10ed"],"982cab9274844481ab5257c61dd20cdd086c7874":["01f50a82714404be52aa55d15bf099840e053b28"],"2315b25db5d1b61a22c0a6f6ed5bb9bcfaed3c44":["889b2f5adff6c973ee729270cf99db2493b4bf2d"],"3443d5ec37378e47ba066b0c611f0555f2ce6eea":["a6ae0d67fbcb75abb0628f060bd9100f952e5d1e"],"b57207e65817f5bca341cd367266fa7ea4a7f572":["96b9c3922db4a36e68b9794bd733e2a1d6bcd9b5"],"40cef235421d22be08d4312a78d480676fbfdc56":["1373174badfc6577d0946cec6f3f30a100b986fd"],"141cbb0c2bca92bb4353e5af93346557f170953e":["d371349f40e06a29c69b8e52ae2940ecea774592"],"b9b40bebc02d9bd71a7325cc8960512ba38c29ce":["0f6d63e554467c9280a80b40ffe6604f0be810ec"],"401f1cc97b3cda131f19ffecf4a8ed9a3a7188e5":["50fba6221ec622f4bd80631d4f96d389c892ca5f"]}[after] == [before]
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
                        "execution": "native isolated Python CLI; input blobs and authenticated parent SHA checked",
                        "python":sys.version})
        print("ORIGINAL_PLANNER_REPLAY " + json.dumps(results[-1], sort_keys=True), flush=True)
        (destination / "receipts.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]).resolve())
