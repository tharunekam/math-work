"""Generate one claimed row through the unchanged bounded Lean witness tool.

Session sess-20261214-0600-3beb. Every output remains an untrusted candidate.
This driver does not compile or accept any generated proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys


def binding(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode()
                                         + b"\0" + data).hexdigest()}


def new_json(path, value):
    with Path(path).open("x") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def verify_inputs(provenance):
    records = [provenance["selection"], *provenance["originals"],
               *provenance["bounded_wrapper_inputs"], *provenance["runtime_binaries"]]
    for item in provenance["tool_copies"]:
        records.extend([item["original"], item["copy"]])
    for item in provenance["dependency_inputs"]:
        records.extend([item["source"], item["object"]])
    for record in records:
        actual = binding(record["path"])
        assert actual == {key: record[key] for key in actual}, record["path"]
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("row", type=int, choices=[690, 695, 697])
    args = parser.parse_args()
    tooling = Path(__file__).resolve().parent
    batch = tooling.parent
    project = batch.parents[3]
    root = project.parent
    runtime = root / "e1052-runtime"
    selection = json.loads((batch / "row-selection.json").read_text())
    selected = next(item for item in selection["rows"] if item["index"] == args.row)
    row = selected["row"]
    assert row["mode"] == "ordinary"
    provenance = json.loads((tooling / "input-provenance.json").read_text())
    before = verify_inputs(provenance)
    evidence = batch / f"row{args.row}"
    evidence.mkdir(exist_ok=False)
    logs = evidence / "logs"
    logs.mkdir()
    prefix = logs / "generate-32-v1"
    command = [sys.executable, str(runtime / "run_bounded.py"),
               "--cwd", str(project), "--prefix", str(prefix),
               "--lean-path", str(runtime), "--timeout", "300", "--rss-mib", "3500",
               "--", "lean", "--run", str(tooling / "Generate.lean"),
               str(row["base"]), str(int(row["certificate"], 16)), row["mode"], "32"]
    new_json(evidence / "generation-inputs.json", {
        "session_id": "sess-20261214-0600-3beb", "claim_commit": provenance["claim_commit"],
        "row": args.row, "selection": selected, "command": command,
        "input_bindings": before, "driver": binding(__file__),
        "proof_status": "UNTRUSTED_GENERATION_ONLY"})
    with (logs / "launcher.stdout.log").open("xb") as out, \
            (logs / "launcher.stderr.log").open("xb") as err:
        completed = subprocess.run(command, stdout=out, stderr=err)
    new_json(evidence / "launcher-receipt.json", {
        "command": command, "exit_code": completed.returncode,
        "stdout": binding(logs / "launcher.stdout.log"),
        "stderr": binding(logs / "launcher.stderr.log")})
    receipt = json.loads(Path(str(prefix) + ".receipt.json").read_text())
    assert completed.returncode == 0 and receipt["exit_code"] == 0, receipt
    assert receipt["stopped_by"] is None and receipt["stderr_bytes"] == 0, receipt
    assert receipt["timeout_seconds"] == 300 and receipt["rss_limit_mib"] == 3500
    assert "-j1" in receipt["command"] and "-M3500" in receipt["command"]
    assert "-DwarningAsError=true" in receipt["command"]
    stdout_path = Path(str(prefix) + ".stdout.log")
    assert binding(stdout_path)["sha256"] == receipt["stdout_sha256"]
    cursor_records, done = [], None
    for line in stdout_path.read_text().splitlines():
        fields = line.split("\t")
        if fields[0] == "CURSOR":
            assert done is None and len(fields) == 3
            assert int(fields[1]) == len(cursor_records)
            assert re.fullmatch(r"[0-9, ()\[\]⟨⟩a-z]+", fields[2])
            cursor_records.append(fields[2])
        elif fields[0] == "DONE":
            assert done is None and len(fields) == 2
            done = int(fields[1])
        else:
            raise AssertionError("Unexpected generator output")
    assert done is not None and done == len(cursor_records) - 1
    assert cursor_records[-1] == "([], 0)"
    assert cursor_records[0].startswith("([(55, some ⟨2048, [31, 223, 607], ⟨1, 1⟩⟩)], ")
    after = verify_inputs(provenance)
    assert before == after
    result = {
        "session_id": "sess-20261214-0600-3beb", "row": args.row,
        "claim_commit": provenance["claim_commit"], "chunk_actions": 32,
        "cursor_count": len(cursor_records), "segment_count": done,
        "terminal": cursor_records[-1], "generator_stdout": binding(stdout_path),
        "elapsed_seconds": receipt["elapsed_seconds"],
        "max_sampled_rss_kib": receipt["max_sampled_rss_kib"],
        "before_after_inputs_match": True, "compiled_dependency_identities": provenance["dependency_inputs"],
        "proof_status": "UNVERIFIED_GENERATED_CANDIDATES"}
    new_json(evidence / "generation-validation.json", result)
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
