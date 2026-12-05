"""Stage the thirteen exact, hash-pinned graph files for the original upstream checker."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


def stage(worker, canonical, packet):
    manifest = json.loads((worker / "checker/direct-packet.json").read_bytes())
    files = manifest["cases"]
    by_role = {item["role"]: item["path"] for item in files}
    if len(files) != 13 or len({item["path"] for item in files}) != len(files):
        raise ValueError("incorrect graph classification size")
    packet.mkdir(parents=True, exist_ok=True)
    for item in files:
        target = Path(item["path"])
        if target.is_absolute() or len(target.parts) != 2 or target.parts[0] not in {"proofs", "reductions"}:
            raise ValueError(target)
        data = (worker / item["source"]).read_bytes()
        if len(data) != item["bytes"] or hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError(f"changed Lean source: {target}")
        if len(data) > 512 * 1024 or (canonical / target).exists():
            raise ValueError(f"cannot stage {target}")
        for destination in [canonical / target, packet / "files" / target]:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)

    lint = packet / "lint"
    lint.mkdir(exist_ok=True)
    for item in files:
        path = item["path"]
        command = [sys.executable, "-I", "tools/lint.py", path, "data/catalog.json"]
        run = subprocess.run(command, cwd=canonical, capture_output=True)
        (lint / (Path(path).name + ".json")).write_bytes(run.stdout)
        if run.returncode or not json.loads(run.stdout)["ok"]:
            raise RuntimeError(run.stdout.decode() + run.stderr.decode())

    (packet / "sha256.txt").write_text("".join(f"{item['sha256']}  {item['path']}\n" for item in files))
    shutil.copyfile(worker / "checker/direct-packet.json", packet / "manifest.json")
    pilot = [by_role["direct distance 9"]]
    groups = [[by_role[f"direct distance {d}"]] for d in range(2, 6)]
    additions = [item["path"] for item in files if item["path"] not in pilot and
                 all(item["path"] not in group for group in groups)]
    for index, path in enumerate(additions):
        groups[index % 4].append(path)
    selections = {"pilot": pilot, **{f"group{i}": paths for i, paths in enumerate(groups)}}
    if sorted(path for paths in selections.values() for path in paths) != sorted(x["path"] for x in files):
        raise ValueError("the checker assignment must cover each path exactly once")
    for name, paths in selections.items():
        (packet / (name + ".txt")).write_text("\n".join(paths) + "\n")
    print(f"Ordinary upstream lint accepted all {len(files)} files. Maximum size {manifest['largest_bytes']} bytes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("packet", type=Path)
    args = parser.parse_args()
    stage(args.worker.resolve(), args.canonical.resolve(), args.packet.resolve())
