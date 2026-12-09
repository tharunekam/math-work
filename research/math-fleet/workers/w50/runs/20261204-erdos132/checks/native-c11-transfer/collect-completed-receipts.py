from pathlib import Path
import ast
import base64
import datetime
import gzip
import hashlib
import json
import platform

work = Path("/tmp/w50-native-c11-1e63gfkk")
transfer = Path("/tmp/w50-c11-transfer")
receipt_path = work / "receipt.json"
assert receipt_path.is_file(), "Completed native receipt is unavailable in this executor"
receipt = json.loads(receipt_path.read_text())
assert receipt["complete"] is True
assert receipt["verified_cases"] == 109 and receipt["verified_nodes"] == 24724
assert len(receipt["commands"]) == 11
assert all(command["exit_status"] == 0 for command in receipt["commands"])
capsule_source = (transfer / "capsule.py").read_text()
assignment = ast.parse(capsule_source).body[0]
payload = json.loads(gzip.decompress(base64.b64decode(ast.literal_eval(assignment.value))))
expected = {row["H"]: row["state"] for row in payload["expected"]}
original = payload["entry"]
source_path = work / original["name"]
assert source_path.stat().st_size == 120863
assert hashlib.sha256(source_path.read_bytes()).hexdigest() == "43f5b114795606c105816438a1d99e7511b2143ea193bb3e1eec6b4defc3d7fa"
actual = {}
for output in sorted(work.glob("c11-*.json")):
    result = json.loads(output.read_text())
    for row in result["cases"]:
        assert row["H"] not in actual
        assert row["state"] == expected[row["H"]]
        assert not row["state"]["frontier"] and not row["state"]["words"]
        actual[row["H"]] = row["state"]
assert set(actual) == set(expected) and len(actual) == 109
assert sum(row["nodes"] for row in actual.values()) == 24724
files = {}
for path in sorted(work.iterdir()):
    if path.suffix == ".json" or path.name.endswith(".log"):
        data = path.read_bytes()
        files[path.name] = {"sha256": hashlib.sha256(data).hexdigest(),
                            "encoding": "base64", "content": base64.b64encode(data).decode("ascii")}
for name in ("capsule.stdout.log", "capsule.stderr.log", "process.json"):
    path = transfer / name
    if path.is_file():
        data = path.read_bytes()
        files["transfer/" + name] = {"sha256": hashlib.sha256(data).hexdigest(),
                                    "encoding": "base64", "content": base64.b64encode(data).decode("ascii")}
summary = {
    "status": "NATIVE_ARITHMETIC_COMPLETE",
    "collected_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "native_tool": "python.exec",
    "python_version": platform.python_version(),
    "node_version": receipt["node_version"],
    "source_commit": original["commit"],
    "source_sha256": original["sha256"],
    "source_bytes": original["bytes"],
    "actual_capsule_sha256": hashlib.sha256(capsule_source.encode()).hexdigest(),
    "verified_cases": 109,
    "verified_nodes": 24724,
    "verified_masks": sorted(actual),
    "zero_words_and_frontiers": True,
    "node_commands": 11,
    "all_node_exit_statuses": 0,
    "Lean_check_performed": False,
    "archived_files": sorted(files),
}
bundle = json.dumps({"summary": summary, "files": files}, sort_keys=True,
                    separators=(",", ":")).encode()
archive = gzip.compress(bundle, compresslevel=9, mtime=0)
encoded = base64.b64encode(archive).decode("ascii")
summary["archive_sha256"] = hashlib.sha256(archive).hexdigest()
summary["archive_bytes"] = len(archive)
summary["archive_base64_sha256"] = hashlib.sha256(encoded.encode("ascii")).hexdigest()
summary["archive_base64_characters"] = len(encoded)
(transfer / "complete-native-receipt.json").write_text(json.dumps(summary, indent=2) + "\n")
(transfer / "complete-native-logs.json.gz.b64").write_text(encoded + "\n")
print(json.dumps(summary, sort_keys=True))
print("ARCHIVE_BASE64_BEGIN")
print(encoded)
print("ARCHIVE_BASE64_END")
