#!/usr/bin/env python3
"""Rebuild the deterministic candidate packet from immutable Git inputs.

This reconstructs candidate data and source only. It does not execute Lean.
Use an existing math-work checkout and an empty staging directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


PREFIX = "verification/e107-reduced-9538/session-l8f5/canonical/"
STEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2"
GATE_REF = "c5ebfd9ef12852631f1f28a64358ab20240c2762"
ORIGINAL_REF = "fdee07216d7c3e2963aa9a13d48065ce57802b6a"
ORIGINAL_PATH = "verification/e107-reduced-9538/session-3823/canonical-r2/candidate/reductions/" + STEM + ".lean"


def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository", type=Path, required=True)
    cli.add_argument("--packet-ref", required=True)
    cli.add_argument("--stage", type=Path, required=True)
    a = cli.parse_args()
    stage = a.stage.resolve()
    if stage.exists() and any(stage.iterdir()):
        raise SystemExit("Stage directory must be empty; existing work is not overwritten")
    stage.mkdir(parents=True, exist_ok=True)

    def read(ref, path):
        return subprocess.check_output(["git", "-C", str(a.repository.resolve()), "show", ref + ":" + path])

    def put(path, data):
        path = stage / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    metadata = json.loads(read(a.packet_ref, PREFIX + "packet/full-packet-manifest.json"))
    source_manifest_bytes = read(a.packet_ref, PREFIX + "packet/inputs.json")
    source_manifest = json.loads(source_manifest_bytes)
    put("packet/inputs.json", source_manifest_bytes)
    for name in ("extract_and_replay.py", "generate_full_packet.py"):
        put("packet/" + name, read(a.packet_ref, PREFIX + "packet/" + name))
    put("packet-copy/convert_copy_and373.py", read(a.packet_ref, PREFIX + "packet-copy/convert_copy_and373.py"))
    original = read(ORIGINAL_REF, ORIGINAL_PATH)
    assert hashlib.sha256(original).hexdigest() == "0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39"
    put("child/reference/accepted-r2.original.lean", original)
    put("interface/accepted-r2-original.lean", original)
    for row in source_manifest["modules"]:
        if row["module"].startswith(("Copy", "E107Support", "E107Bounded", "E107MaskSample")) or row["module"] == "BoundCore":
            data = read(row["snapshot_commit"], row["path"])
            assert ident(data) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}, row["module"]
            put("packet/reference/" + row["module"] + ".lean", data)
    root = read(a.packet_ref, "lemmas/E107CanonicalL8f5/full-candidate/reductions/" + STEM + ".lean")
    assert ident(root) == {k: metadata["root"][k] for k in ("bytes", "sha256", "git_blob")}
    put("interface/candidate/reductions/" + STEM + ".lean", root)
    child_path = "reductions/" + STEM + ".H1.R1.lean"
    put("child/" + child_path, read(GATE_REF, "lemmas/E107CanonicalL8f5/candidate/" + child_path))
    commands = [stage / "packet-copy/convert_copy_and373.py",
                stage / "packet/extract_and_replay.py", stage / "packet/generate_full_packet.py"]
    for script in commands:
        subprocess.run([sys.executable, str(script)], check=True, cwd=stage)
    generated = json.loads((stage / "packet/full-packet-manifest.json").read_bytes())
    assert generated == metadata, "Generated full manifest differs"
    for row in [metadata["root"]] + metadata["files"]:
        path = row["path"]
        actual = (stage / "full-candidate" / path).read_bytes()
        committed = read(a.packet_ref, "lemmas/E107CanonicalL8f5/full-candidate/" + path)
        assert actual == committed, path
        assert ident(actual) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}, path
    print(json.dumps({"reproduced_files": len(metadata["files"]) + 1,
                      "all_source_bytes_equal_committed_packet": True,
                      "native_lean_checked": False, "stock_checked": False}))


if __name__ == "__main__":
    main()
