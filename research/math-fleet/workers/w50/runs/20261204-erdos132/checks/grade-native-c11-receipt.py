"""Replay the immutable C11 search and preserve its complete native evidence."""
import base64
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

packet, destination = [Path(value).resolve() for value in sys.argv[1:]]
destination.mkdir(parents=True, exist_ok=True)
source = packet / "geometry/nineteen-nine/native-c11-minimum-rank-runner.cjs"
reference = packet / "geometry/nineteen-nine/primary-eleven-minimum-rank-excluded.json"
output = destination / "result.json"
stdout = destination / "node.stdout.log"
stderr = destination / "node.stderr.log"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

started = time.monotonic()
receipt = {
    "started_at": datetime.now(timezone.utc).isoformat(),
    "python": sys.version,
    "platform": platform.platform(),
    "run_id": os.environ.get("GITHUB_RUN_ID"),
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "original_module_commit": "73e3fd6b4bf03b9175dba97dfb727a2355f9c2ef",
    "process_exit_status": None,
    "passed": False,
}
try:
    receipt["node"] = subprocess.check_output(["node", "--version"], text=True).strip()
    head = subprocess.check_output(["git", "-C", str(packet), "rev-parse", "HEAD"], text=True).strip()
    assert head == receipt["worker_commit"], "worker commit mismatch"
    receipt["source_sha256"] = digest(source.read_bytes())
    receipt["reference_sha256"] = digest(reference.read_bytes())
    assert receipt["source_sha256"] == "43f5b114795606c105816438a1d99e7511b2143ea193bb3e1eec6b4defc3d7fa"
    assert receipt["reference_sha256"] == "391984e2394566e64d10f18a29e373780a45caf96e2a157dc156040f42bdaed5"
    shutil.copyfile(source, destination / source.name)
    shutil.copyfile(reference, destination / "reference.json")
    command = ["node", str(source), str(output), "20000"]
    receipt["command"] = command
    save(destination / "process.json", receipt)
    with stdout.open("wb") as out, stderr.open("wb") as err:
        process = subprocess.run(command, stdout=out, stderr=err, timeout=2400)
    receipt["process_exit_status"] = process.returncode
    assert process.returncode == 0, "native Node exited unsuccessfully"
    actual = json.loads(output.read_text(encoding="utf-8"))
    expected = json.loads(reference.read_text(encoding="utf-8"))
    assert actual["sourceCommit"] == receipt["original_module_commit"]
    assert actual["canonicalCases"] == actual["selectedCases"] == 109
    assert len(actual["cases"]) == len(expected["cases"]) == 109
    expected_states = {row["H"]: row["state"] for row in expected["cases"]}
    actual_states = {row["H"]: row["state"] for row in actual["cases"]}
    assert len(actual_states) == 109 and actual_states == expected_states, "full state mismatch"
    assert actual["complete"] is True and actual["nodes"] == 24724
    assert all(not state["words"] and not state["frontier"] for state in actual_states.values())
    receipt.update(passed=True, cases=109, nodes=24724,
                   all_exact_states_match=True, words=0, frontier=0)
except Exception as error:
    receipt["diagnostic"] = type(error).__name__ + ": " + str(error)
finally:
    receipt["finished_at"] = datetime.now(timezone.utc).isoformat()
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 6)
    files = {}
    for path in sorted(destination.iterdir()):
        if path.is_file():
            data = path.read_bytes()
            files[path.name] = {"sha256": digest(data), "bytes": len(data),
                                "content_utf8": data.decode("utf-8")}
    archive = json.dumps({"receipt": receipt, "files": files},
                         ensure_ascii=False, sort_keys=True).encode("utf-8")
    compressed = gzip.compress(archive, mtime=0)
    encoded = base64.b64encode(compressed).decode("ascii")
    (destination / "complete-native-logs.json.gz.b64").write_text(encoded + "\n", encoding="ascii")
    final = dict(receipt, archive_sha256=digest(archive), gzip_sha256=digest(compressed),
                 base64_sha256=digest(encoded.encode("ascii")),
                 archived_files={name: {"sha256": value["sha256"], "bytes": value["bytes"]}
                                 for name, value in files.items()})
    save(destination / "complete-native-receipt.json", final)
    print("NATIVE_C11_RECEIPT " + json.dumps(final, sort_keys=True), flush=True)
    print("NATIVE_C11_ARCHIVE " + encoded, flush=True)
sys.exit(0 if receipt["passed"] else 1)
