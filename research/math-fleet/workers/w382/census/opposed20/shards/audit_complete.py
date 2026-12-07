"""Independently recombine full join receipts and validate every census input word."""

from pathlib import Path
import hashlib
import json
import os
import subprocess
import time


root = Path(__file__).resolve().parent
population = root.parent / "original-src/census/population21"
output = root / "full"
manifest = json.loads((population / "manifest.json").read_bytes())
source_hashes = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                 for name in ["join_shard.cpp", "frontier_search.hpp", "census.hpp", "run.py"]}
records = []
cursor = 0
inputs = []
for index, chunk in enumerate(manifest["chunks"]):
    path = population / chunk["name"]
    assert hashlib.sha256(path.read_bytes()).hexdigest() == chunk["sha256"]
    assert chunk["first"] == cursor and chunk["stop"] > cursor
    inputs.extend([str(path), str(chunk["prior"])])
    receipt_path = output / f"part-{index}-0-4194304.json"
    raw = receipt_path.read_bytes()
    receipt = json.loads(raw)
    assert receipt["exit_status"] == 0 and receipt["stderr"] == ""
    assert receipt["sources"] == source_hashes
    assert receipt["part"] == index
    assert receipt["population_sha256"] == manifest["unpacked_uint64_le_sha256"]
    assert receipt["bounds"] == [0, 2**22, cursor, chunk["stop"]]
    assert receipt["command"][1:17] == inputs + [
        item for remaining in manifest["chunks"][index + 1:]
        for item in [str(population / remaining["name"]), str(remaining["prior"])]]
    assert list(map(int, receipt["command"][-4:])) == receipt["bounds"]
    counters, steps = [list(map(int, line.split())) for line in receipt["stdout"].splitlines()]
    assert counters == receipt["bounds"] + [receipt["forward_pairs"], receipt["physical_joint_pairs"],
                                             receipt["free_pairs"], receipt["fingerprint_mod_2pow64"]]
    assert steps == receipt["witness_counts_by_step"] and len(steps) == 29
    assert all(value >= 0 for value in steps)
    assert sum(steps) == receipt["physical_joint_pairs"] and receipt["free_pairs"] == 0
    records.append(receipt)
    cursor = chunk["stop"]
assert cursor == 8281508 and len(records) == 8
totals = {
    "forward_pairs": sum(record["forward_pairs"] for record in records),
    "joint_pairs": sum(record["physical_joint_pairs"] for record in records),
    "free_pairs": sum(record["free_pairs"] for record in records),
    "fingerprint": sum(record["fingerprint_mod_2pow64"] for record in records) % 2**64,
    "witness_counts_by_step": [sum(record["witness_counts_by_step"][index] for record in records)
                               for index in range(29)],
}
assert totals["forward_pairs"] == 13147146896
assert totals["joint_pairs"] == 2892294 and totals["free_pairs"] == 0
assert sum(totals["witness_counts_by_step"]) == totals["joint_pairs"]
assert json.loads((output / "total-0-4194304.json").read_bytes()) == {
    "exit_status": 0, "rows": cursor, "borders": [0, 2**22], "parts": 8, "totals": totals}

binary = output / "validate_population"
compile_command = ["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                   str(root / "validate_population.cpp"), "-o", str(binary)]
subprocess.run(compile_command, check=True)
command = [str(binary), *inputs]
digest = hashlib.sha256()
started = time.monotonic()
cpu_before = os.times()
with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
    for block in iter(lambda: process.stdout.read(1024 * 1024), b""):
        digest.update(block)
    stderr = process.stderr.read().decode()
    status = process.wait()
cpu_after = os.times()
assert status == 0, stderr
rows, last = map(int, stderr.split())
assert rows == cursor
assert digest.hexdigest() == manifest["unpacked_uint64_le_sha256"]
report = {
    "scope": "Complete native census-input validation and independent recombination of all eight original joint-search receipts.",
    "ordinary_lean_domain_coverage": False,
    "rows": rows,
    "last_word": last,
    "all_rows_have21_points_and_no4AP": True,
    "unpacked_uint64_le_sha256": digest.hexdigest(),
    "compile": compile_command,
    "command": command,
    "exit_status": status,
    "stderr": stderr,
    "seconds": time.monotonic() - started,
    "cpu_seconds": cpu_after.children_user + cpu_after.children_system - cpu_before.children_user - cpu_before.children_system,
    "source_sha256": hashlib.sha256((root / "validate_population.cpp").read_bytes()).hexdigest(),
    "audit_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "original_receipts": [{"part": index, "sha256": hashlib.sha256((output / f"part-{index}-0-4194304.json").read_bytes()).hexdigest()}
                          for index in range(8)],
    "totals": totals,
}
pending = output / "independent-complete-audit.pending.json"
pending.write_text(json.dumps(report, indent=2) + "\n")
assert json.loads(pending.read_bytes()) == report
pending.replace(output / "independent-complete-audit.json")
print(json.dumps(report, indent=2), flush=True)
