"""Reconstruct the marked graph cases and lint them with the unmodified OMA checker."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main(worker, canonical, packet):
    base = json.loads((worker / "checker/verified-stock-packet.json").read_bytes())
    meta = json.loads((worker / "checker/marked-packet.json").read_bytes())
    for obj, wanted in (("HEAD", base["canonical"]), ("HEAD:tools/check.sh", base["stock_checker_blob"]),
                        ("HEAD:tools/lint.py", base["checked_paths"][2]["blob"]),
                        ("HEAD:" + base["parent_path"], base["parent_blob"])):
        actual = subprocess.check_output(["git", "rev-parse", obj], cwd=canonical, text=True).strip()
        if actual != wanted:
            raise ValueError(f"stock object differs for {obj}")
    if len(meta["files"]) != 16:
        raise ValueError("expected all sixteen files")
    packet.mkdir(parents=True, exist_ok=True)
    out = packet / "files"
    for script, args, report in (
        ("partition_distance_forks.mjs", [], "regions"),
        ("marked_packet.mjs", [out], "regeneration"),
        ("verify_marked_graphs.mjs", [out], "geometry"),
    ):
        result = subprocess.run(["node", worker / "search" / script, *args], capture_output=True, timeout=360)
        (packet / (report + ".json")).write_bytes(result.stdout)
        (packet / (report + ".stderr.log")).write_bytes(result.stderr)
        result.check_returncode()
    if (packet / "regions.json").read_bytes() != (worker / "checker/marked-distance-partitions.json").read_bytes():
        raise ValueError("independent graph reachability differs")
    if json.loads((packet / "geometry.json").read_bytes()) != json.loads((worker / "checker/marked-graphs.json").read_bytes()):
        raise ValueError("independent graph labels differ")
    for file in meta["files"]:
        path = file["path"]
        raw = (out / path).read_bytes()
        original = (worker / ("proved-packet" if file.get("unchanged") else "marked-packet") / path).read_bytes()
        if original != raw or hashlib.sha256(raw).hexdigest() != file["sha256"] or len(raw) != file["bytes"]:
            raise ValueError("committed proof differs: " + path)
        target = canonical / path
        if target.exists():
            raise ValueError("canonical target exists: " + path)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    failed = []
    for file in meta["files"]:
        path = file["path"]
        result = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", path, "data/catalog.json"],
                                cwd=canonical, capture_output=True)
        receipt = packet / "lint" / (Path(path).name + ".json")
        receipt.parent.mkdir(exist_ok=True)
        receipt.write_bytes(result.stdout)
        receipt.with_suffix(".stderr.log").write_bytes(result.stderr)
        if result.returncode or not json.loads(result.stdout)["ok"]:
            print(path, result.stdout.decode(errors="replace"), flush=True)
            failed.append(path)
    if failed:
        raise ValueError("canonical linter rejected " + ", ".join(failed))
    probe = next(f["path"] for f in meta["files"] if f["path"] == base["files"][2]["path"][:-5]+".R1.H2.lean")
    (packet / "region-probe.txt").write_bytes((probe+"\n").encode())
    (packet / "sha256.txt").write_bytes("".join(f["sha256"]+"  "+f["path"]+"\n" for f in meta["files"]).encode())
    (packet / "manifest.json").write_bytes(json.dumps(meta, indent=2).encode()+b"\n")
    print("W402_MARKED_PREFLIGHT", len(meta["files"]), sum(g["active"] for g in meta["regions"]), probe, flush=True)


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
