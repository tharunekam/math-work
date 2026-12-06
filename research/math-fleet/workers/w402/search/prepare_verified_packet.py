"""Reconstruct the eight verified distance certificates and lint their canonical files."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main(worker, canonical, packet):
    spec = json.loads((worker / "checker/verified-stock-packet.json").read_bytes())
    packet.mkdir(parents=True, exist_ok=True)
    for obj, expected in [("HEAD", spec["canonical"]),
                          ("HEAD:" + spec["parent_path"], spec["parent_blob"]),
                          ("HEAD:tools/check.sh", spec["stock_checker_blob"]),
                          ("HEAD:tools/lint.py", spec["checked_paths"][2]["blob"])]:
        actual = subprocess.check_output(["git", "rev-parse", obj], cwd=canonical).decode().strip()
        if actual != expected:
            raise ValueError("canonical object differs: " + obj)
    files = spec["files"]
    if len(files) != 7 or len({f["path"] for f in files}) != 7:
        raise ValueError("incomplete seven-file proof")
    for f in files:
        source = (worker / f["source"]).read_bytes()
        if digest(source) != f["sha256"] or len(source) != f["bytes"] or len(source) > 512 * 1024:
            raise ValueError("canonical source mismatch: " + f["path"])
        for parent in [canonical, packet / "files"]:
            path = parent / f["path"]
            if path.exists():
                raise ValueError("target is already present: " + str(path))
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(source)
    failed = []
    for f in files:
        args = [sys.executable, "-I", "-X", "utf8", "tools/lint.py", f["path"], "data/catalog.json"]
        check = subprocess.run(args, cwd=canonical, capture_output=True)
        report = packet / "lint" / (Path(f["path"]).name + ".json")
        report.parent.mkdir(exist_ok=True)
        report.write_bytes(check.stdout)
        report.with_suffix(".stderr.log").write_bytes(check.stderr)
        if check.returncode or not json.loads(check.stdout)["ok"]:
            print(check.stdout.decode(errors="replace"), flush=True)
            failed.append(f["path"])
    if failed:
        raise ValueError("original canonical linter rejected: " + ", ".join(failed))
    with TemporaryDirectory() as temp:
        cmd = ["node", worker / spec["reconstruction"], worker, temp]
        result = subprocess.run(cmd, capture_output=True, timeout=300)
        (packet / "reconstruction.json").write_bytes(result.stdout)
        (packet / "reconstruction.stderr.log").write_bytes(result.stderr)
        result.check_returncode()
        for f in files:
            if (Path(temp) / f["path"]).read_bytes() != (worker / f["source"]).read_bytes():
                raise ValueError("independent reconstruction differs: " + f["path"])
    for lane, indices in {"pilot":[0,1,6],"group0":[2],"group1":[3],"group2":[4],"group3":[5]}.items():
        (packet / (lane + ".txt")).write_bytes("".join(files[i]["path"]+"\n" for i in indices).encode())
    (packet / "sha256.txt").write_bytes("".join(f["sha256"]+"  "+f["path"]+"\n" for f in files).encode())
    (packet / "manifest.json").write_bytes(json.dumps(spec, indent=2).encode() + b"\n")
    print("W402_VERIFIED_DISTANCES", json.dumps({"rows": spec["replay"]["rows"], "files":
        [{"path": f["path"], "sha256": f["sha256"]} for f in files]}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker", "canonical", "packet"):
        parser.add_argument(name, type=lambda raw: Path(raw).resolve())
    main(**vars(parser.parse_args()))
