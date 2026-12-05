"""Check the 348 original complete simplices and the two subsequent facet mixtures in Lean."""
import json
import os
from pathlib import Path
import subprocess

from catalogue import GEOMETRY, PACKETS
from kernel import RESULT, digest, main as check_modules


def complete(node):
    if not isinstance(node, dict):
        return False
    if "policies" in node:
        return bool(node["policies"])
    children = node.get("children", [])
    return len(children) == 2 and all(complete(child) for child in children)


def main():
    shard, shards = int(os.environ["SHARD"]), int(os.environ["SHARDS"])
    if not 0 <= shard < shards:
        raise ValueError("invalid partition")
    for name, expected in GEOMETRY.items():
        if digest(PACKETS / name) != expected:
            raise ValueError(f"geometry changed at {name}")
    sources = {}
    packets = {}
    for name, count in (("checkpoint-2", 348), ("facet-mixtures", 2)):
        path = PACKETS / (name + ".json")
        receipt = json.loads((PACKETS / (name + "-receipt.json")).read_text())
        if digest(path) != receipt["sha256"]:
            raise ValueError(f"incorrect input for {name}")
        entries = json.loads(path.read_text())
        ids = [int(key) for key, value in entries.items() if complete(value)]
        if len(ids) != count or any(i in packets or not 0 <= i < 1006 for i in ids):
            raise ValueError(f"incorrect coverage for {name}")
        packets.update({i: path for i in ids})
    if set(i for i, path in packets.items() if path.name == "facet-mixtures.json") != {254, 811}:
        raise ValueError("unexpected facet roots")
    records = {}
    outdir = RESULT / "sources"
    outdir.mkdir(exist_ok=True)
    for i, path in sorted(packets.items()):
        if i % shards != shard:
            continue
        module = f"Root{i}"
        dest = outdir / (module + ".lean")
        cmd = ["node", str(PACKETS / "lean/emit.cjs"), str(path), str(i), str(dest)]
        row = json.loads(subprocess.check_output(cmd, text=True))
        if row["simplex"] != i or row["internal"] + 1 != row["leaves"]:
            raise ValueError(f"incomplete subdivision at {i}")
        records[i] = dict(row, packet=path.name, source_sha256=digest(dest))
        sources[module] = dest
    manifest = dict(worker_commit=os.environ["GITHUB_SHA"], shard=shard, shards=shards,
                    geometry=GEOMETRY, complete_population=len(packets), roots=records)
    (RESULT / "catalogue.json").write_text(json.dumps(manifest, indent=2) + "\n")
    check_modules(sources)


if __name__ == "__main__":
    main()
