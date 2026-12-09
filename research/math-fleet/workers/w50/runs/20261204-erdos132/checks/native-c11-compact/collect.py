from pathlib import Path
import base64
import datetime
import gzip
import hashlib
import json

transfer = Path("/tmp/w50-c11-compact")
exit_status = native_process.poll()
assert exit_status == 0, {"node_exit_status": exit_status}
native_stdout.close()
native_stderr.close()
payload = json.loads((transfer / "payload.json").read_bytes())
result = json.loads((transfer / "result.json").read_bytes())
process_receipt = json.loads((transfer / "process.json").read_bytes())
expected = {row["H"]: row["state"] for row in payload["expected"]}
actual = {row["H"]: row["state"] for row in result["cases"]}
assert len(result["cases"]) == len(actual) == len(expected) == 109
assert set(actual) == set(expected)
for mask, state in actual.items():
    assert state == expected[mask], mask
    assert not state["frontier"] and not state["words"], mask
assert result["complete"] is True and result["nodes"] == 24724
assert sum(state["nodes"] for state in actual.values()) == 24724
entry = payload["entry"]
source = (transfer / entry["name"]).read_bytes()
assert len(source) == entry["bytes"]
assert hashlib.sha256(source).hexdigest() == entry["sha256"]
summary = {
    "status": "NATIVE_ARITHMETIC_COMPLETE",
    "completed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    **process_receipt,
    "node_exit_status": exit_status,
    "verified_cases": 109,
    "verified_nodes": 24724,
    "verified_masks": sorted(actual),
    "zero_words_and_frontiers": True,
    "all_exact_states_match": True,
    "Lean_check_performed": False,
}
(transfer / "verification.json").write_text(json.dumps(summary, indent=2) + "\n")
files = {}
for name in ("result.json", "node.stdout.log", "node.stderr.log",
             "process.json", "verification.json"):
    data = (transfer / name).read_bytes()
    files[name] = {"sha256": hashlib.sha256(data).hexdigest(),
                   "content": data.decode("utf-8")}
archive_json = json.dumps({"summary": summary, "files": files}, sort_keys=True,
                         separators=(",", ":")).encode("utf-8")
archive = gzip.compress(archive_json, compresslevel=9, mtime=0)
encoded = base64.b64encode(archive).decode("ascii")
summary.update({
    "archived_files": sorted(files),
    "archive_sha256": hashlib.sha256(archive).hexdigest(),
    "archive_bytes": len(archive),
    "archive_base64_sha256": hashlib.sha256(encoded.encode("ascii")).hexdigest(),
    "archive_base64_characters": len(encoded),
})
(transfer / "complete-native-receipt.json").write_text(json.dumps(summary, indent=2) + "\n")
(transfer / "complete-native-logs.json.gz.b64").write_text(encoded + "\n")
print(json.dumps(summary, sort_keys=True))
print("ARCHIVE_BASE64_BEGIN")
print(encoded)
print("ARCHIVE_BASE64_END")
