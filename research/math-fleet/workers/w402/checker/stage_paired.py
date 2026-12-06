"""Reproduce, independently audit and stage the current seven exact graph proof files."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def stage(worker, canonical, packet):
    sys.path.insert(0, str(worker / "search"))
    from paired_packet import build
    packet.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker/paired-packet.json").read_bytes())
    entries = manifest["files"]
    reconstructed = build(worker, packet / "files")
    (packet / "source-reproduction.json").write_text(
        json.dumps(reconstructed, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    paths = {entry["path"] for entry in entries}
    if len(entries) != 7 or len(paths) != 7:
        raise ValueError("expected two reductions and five proofs")
    hashes = []
    data = {}
    for item in entries:
        path = Path(item["path"])
        if path.is_absolute() or len(path.parts) != 2 or path.parts[0] not in {"proofs", "reductions"}:
            raise ValueError(path)
        source = (packet / "files" / path).read_bytes()
        digest = hashlib.sha256(source).hexdigest()
        if digest != item["sha256"] or len(source) != item["bytes"] or len(source) > 512 * 1024:
            raise ValueError(f"source changed: {path}")
        if (canonical / path).exists():
            raise ValueError(f"overlap with the pinned canonical base: {path}")
        dest = canonical / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(source)
        data[item["role"]] = item["path"], source.decode()
        hashes.append(digest + "  " + item["path"])

    lint = packet / "lint"
    lint.mkdir(exist_ok=True)
    for item in entries:
        command = [sys.executable, "-I", "tools/lint.py", item["path"], "data/catalog.json"]
        run = subprocess.run(command, cwd=canonical, capture_output=True)
        (lint / (Path(item["path"]).name + ".json")).write_bytes(run.stdout)
        if run.returncode or not json.loads(run.stdout)["ok"]:
            raise RuntimeError(run.stdout.decode() + run.stderr.decode())

    audits = packet / "numerical"
    audits.mkdir(exist_ok=True)
    rows = branches = 0
    for distance in range(2, 10):
        path, _ = data[f"distance {distance}"] if distance <= 5 else data["distance six or greater"]
        command = ["node", str(worker / "search/audit_subset_source.mjs"),
                   str(packet / "files" / path), str(distance), "--check-mask-actions"]
        check = subprocess.run(command, capture_output=True)
        (audits / f"distance{distance}.json").write_bytes(check.stdout)
        (audits / f"distance{distance}.stderr").write_bytes(check.stderr)
        (audits / f"distance{distance}.command.json").write_text(
            json.dumps({"arguments": command, "exit": check.returncode},
                       indent=2) + "\n", encoding="utf-8")
        if check.returncode:
            raise RuntimeError(check.stdout.decode() + check.stderr.decode())
        audit = json.loads(check.stdout)
        if audit["distance"] != distance or audit["ear_mask"] is not None:
            raise ValueError(f"incorrect numerical scope at distance {distance}")
        rows += audit["rows"]
        branches += audit["branch_witnesses"]
    if (rows, branches) != (71134, 1228587):
        raise ValueError("the eight literal proofs changed their combined coverage")

    selections = {"pilot": [data["distance six or greater"][0]]}
    for i in range(4):
        selections[f"group{i}"] = [data[f"distance {i+2}"][0]]
    selections["group0"].insert(0, data["original problem"][0])
    selections["group1"].insert(0, data["distance five or greater"][0])
    if sorted(p for group in selections.values() for p in group) != sorted(paths):
        raise ValueError("incomplete stock checker assignment")
    for lane, group in selections.items():
        (packet / f"{lane}.txt").write_text("\n".join(group) + "\n")
    (packet / "sha256.txt").write_text("\n".join(hashes) + "\n")
    (packet / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Upstream lint accepted all seven files. Independent replay checked {rows} rows and {branches} branches.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("packet", type=Path)
    args = parser.parse_args()
    stage(args.worker.resolve(), args.canonical.resolve(), args.packet.resolve())
