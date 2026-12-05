"""Stage seven ordinary Lean files and replay the eight direct numerical modules from their literal bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def stage(worker, canonical, packet):
    manifest = json.loads((worker / "checker/seven-packet.json").read_bytes())
    entries = manifest["cases"]
    paths = {entry["path"] for entry in entries}
    if len(entries) != 7 or len(paths) != 7:
        raise ValueError("expected two reductions and five proofs")
    hashes = []
    data = {}
    for item in entries:
        path = Path(item["path"])
        if path.is_absolute() or len(path.parts) != 2 or path.parts[0] not in {"proofs", "reductions"}:
            raise ValueError(path)
        source = (worker / item["source"]).read_bytes()
        digest = hashlib.sha256(source).hexdigest()
        if digest != item["sha256"] or len(source) != item["bytes"] or len(source) > 512 * 1024:
            raise ValueError(f"source changed: {path}")
        if (canonical / path).exists():
            raise ValueError(f"overlap with the pinned canonical base: {path}")
        for dest in [packet / "files" / path, canonical / path]:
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
    with tempfile.TemporaryDirectory() as temporary:
        for d in range(2, 10):
            _, text = data[f"distance {d}"] if d <= 5 else data["distance six or greater"]
            name = f"Erdos64BoundedCycles.LocalDistance{d}"
            begin = text.index("namespace " + name + "\n")
            delimiter = "end " + name + "\n"
            end = text.index(delimiter, begin) + len(delimiter)
            module = Path(temporary) / f"Distance{d}.lean"
            module.write_text(text[begin:end])
            check = subprocess.run(["node", str(worker / "search/audit_saturated_source.mjs"), str(module)],
                                   capture_output=True, check=True)
            (audits / f"distance{d}.json").write_bytes(check.stdout)
            audit = json.loads(check.stdout)
            if audit["distance"] != d or audit["ear_mask"] is not None:
                raise ValueError(f"incorrect numerical scope at distance {d}")
            rows += audit["rows"]
            branches += audit["branch_witnesses"]
    if (rows, branches) != (71134, 1228587):
        raise ValueError("the eight literal proofs changed their combined coverage")

    selections = {"pilot": [data["distance six or greater"][0]]}
    for i in range(4):
        selections[f"group{i}"] = [data[f"distance {i+2}"][0]]
    selections["group0"].append(data["original problem"][0])
    selections["group1"].append(data["distance five or greater"][0])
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
