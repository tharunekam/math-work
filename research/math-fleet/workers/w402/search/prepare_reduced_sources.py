"""Reconstruct a seven-file graph proof and run the unchanged upstream linter."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

LANES = {"pilot": [0, 1, 6], "group0": [2], "group1": [3], "group2": [4], "group3": [5]}


def main(worker, canonical, packet, layout):
    packet.mkdir(parents=True, exist_ok=True)
    if layout == "paged":
        manifest = json.loads((worker / "checker/paged-stock-packet.json").read_bytes())
        previous = json.loads((worker / "checker/verified-stock-packet.json").read_bytes())
        if manifest["rows"] != 71134 or [f["path"] for f in manifest["files"]] != [f["path"] for f in previous["files"]]:
            raise ValueError("the full paged search or canonical file set changed")
    else:
        manifest = json.loads((worker / "checker/self-contained-packet.json").read_bytes())
        previous = json.loads((worker / "checker/growth-packet.json").read_bytes())
        if manifest["rows"] != 12272 or manifest["positive_extensions"] != 194270:
            raise ValueError("the reduced search census changed")
    if manifest["parent_path"] != previous["parent_path"] or manifest["parent_blob"] != previous["parent_blob"]:
        raise ValueError("the registered graph target changed")
    def git_object(name):
        return subprocess.check_output(["git", "rev-parse", "--verify", name], cwd=canonical).decode().strip()
    if git_object("HEAD") != manifest["canonical"]:
        raise ValueError("unexpected upstream checkout")
    for dependency in manifest["checked_paths"][:3]:
        if git_object("HEAD:"+dependency["p"]) != dependency["blob"]:
            raise ValueError("upstream checker or prerequisite differs")
    files = manifest["files"]
    if [f["index"] for f in files] != list(range(7)) or len({f["path"] for f in files}) != 7:
        raise ValueError("incomplete seven-file set")
    lint = packet / "lint"
    lint.mkdir()
    with TemporaryDirectory() as tmp:
        generated = Path(tmp)
        command = ["node", worker / manifest["reconstruction"], worker, generated]
        check = subprocess.run(command, capture_output=True, timeout=300)
        (packet / "reconstruction.json").write_bytes(check.stdout)
        (packet / "reconstruction.stderr.log").write_bytes(check.stderr)
        check.check_returncode()
        for file in files:
            raw = (worker / file["source"]).read_bytes()
            if (len(raw) != file["bytes"] or len(raw) > 512 * 1024 or
                    hashlib.sha256(raw).hexdigest() != file["sha256"] or (generated / file["path"]).read_bytes() != raw):
                raise ValueError("exact source mismatch: "+file["path"])
            for root in [packet / "files", canonical]:
                target = root / file["path"]
                if target.exists():
                    raise ValueError("destination already exists: "+str(target))
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
        for file in files:
            args = [sys.executable, "-I", "-X", "utf8", "tools/lint.py", file["path"], "data/catalog.json"]
            outcome = subprocess.run(args, cwd=canonical, capture_output=True)
            report = lint / (Path(file["path"]).name + ".json")
            report.write_bytes(outcome.stdout)
            report.with_suffix(".stderr.log").write_bytes(outcome.stderr)
            outcome.check_returncode()
            if json.loads(outcome.stdout)["ok"] is not True:
                raise ValueError("canonical lint rejected "+file["path"])
    for lane, indices in LANES.items():
        (packet / (lane+".txt")).write_bytes("".join(files[i]["path"]+"\n" for i in indices).encode())
    (packet/"sha256.txt").write_bytes("".join(f["sha256"]+"  "+f["path"]+"\n" for f in files).encode())
    (packet/"manifest.json").write_bytes(json.dumps(manifest, indent=2).encode()+b"\n")
    print("W402_REDUCED_SOURCES " + json.dumps({"registered_rows":manifest["rows"],
          "layout":layout, "files":files}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["worker","canonical","packet"]:
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    parser.add_argument("--layout", choices=["reduced","paged"], default="reduced")
    main(**vars(parser.parse_args()))
