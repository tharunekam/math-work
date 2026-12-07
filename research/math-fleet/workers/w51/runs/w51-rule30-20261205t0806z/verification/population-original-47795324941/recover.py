"""Authenticate both original population-checker archives and their kernel outputs."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import zipfile

manifest_path = Path(sys.argv[1])
destination = Path(sys.argv[2])
destination.mkdir(parents=True, exist_ok=True)
expected = json.loads(manifest_path.read_text())

def sha(data):
    return hashlib.sha256(data).hexdigest()

for entry in expected["runs"]:
    metadata = entry["artifact"]
    raw = subprocess.check_output(["gh", "api",
        f"repos/tharunekam/math-work/actions/artifacts/{metadata['id']}/zip"])
    assert len(raw) == metadata["bytes"] and sha(raw) == metadata["sha256"]
    run_dir = destination / str(entry["run"])
    run_dir.mkdir(exist_ok=True)
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        names = archive.namelist()
        assert len(names) == len(set(names)) and archive.testzip() is None
        receipt_bytes = archive.read("clean-receipt.json")
        receipt = json.loads(receipt_bytes)
        assert receipt["commit"] == entry["commit"]
        assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["version"]
        assert [r["module"] for r in receipt["records"]] == [
            "W51SevenHistory", "W51ForcedPhysicalPopulation"]
        for record in receipt["records"]:
            module = record["module"]
            source = archive.read(module + ".lean")
            stdout = archive.read(module + ".stdout")
            stderr = archive.read(module + ".stderr")
            assert sha(source) == record["source_sha256"]
            assert sha(stdout) == record["stdout_sha256"] and sha(stderr) == record["stderr_sha256"]
            if record["olean_bytes"]:
                obj = archive.read(module + ".olean")
                assert len(obj) == record["olean_bytes"] and sha(obj) == record["olean_sha256"]
            if record["passed"]:
                assert record["exit"] == 0 and not record["diagnostics"] and not stderr
                assert record["olean_bytes"] > 0 and record["axioms"]
                assert all(set(axes) <= {"propext", "Classical.choice", "Quot.sound"}
                           for axes in record["axioms"].values())
            if module == "W51ForcedPhysicalPopulation":
                git = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
                assert git == entry["source_blob"]
                if entry["conclusion"] == "success":
                    assert record["passed"] and len(record["axioms"]) == 5
                else:
                    assert record["exit"] == 1 and not record["passed"]
                    assert {d["pos"]["line"] for d in record["diagnostics"]} == {237, 280}
            (run_dir / (module + ".stdout")).write_bytes(stdout)
            (run_dir / (module + ".stderr")).write_bytes(stderr)
            print("W51_POPULATION_ORIGINAL", entry["run"], module, json.dumps(record, sort_keys=True))
        (run_dir / "clean-receipt.json").write_bytes(receipt_bytes)
        members = {name: sha(archive.read(name)) for name in names}
        custody = {"run": entry["run"], "job": entry["job"], "commit": entry["commit"],
                   "original_zip_sha256": sha(raw), "original_zip_bytes": len(raw),
                   "members": members, "original_receipt_sha256": sha(receipt_bytes)}
        (run_dir / "members.json").write_text(json.dumps(custody, indent=2) + "\n")
        print("W51_POPULATION_CUSTODY", json.dumps(custody, sort_keys=True))
