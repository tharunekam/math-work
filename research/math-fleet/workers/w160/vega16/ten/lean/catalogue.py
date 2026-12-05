"""Bind each complete packet to its catalogue entry, then check its real sparse-half theorem."""
import json
import os
from pathlib import Path
import re
import subprocess

from kernel import SOURCE, RESULT, digest, main as check_modules

PACKETS = SOURCE / "ten"
FAMILIES = re.compile(r"(?:subdivided-regions-\d+|priced-regions-\d+|recovered-depth-four|hard-depth-six-\d+|fresh-depth-five-\d+|alternate-edge-depth-(?:seven|eight)-\d+|branching-depth-eight-\d+)")
GEOMETRY = {
    "polytope.json": "fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07",
    "triangulation.json": "b7d693f549af159b46e2eb4ae6bacf15313b8cc4a99ef73f549b92baa0e8f149",
}


def main():
    shard, shards = int(os.environ["SHARD"]), int(os.environ["SHARDS"])
    if not 0 <= shard < shards:
        raise ValueError("invalid shard")
    for name, expected in GEOMETRY.items():
        if digest(PACKETS / name) != expected:
            raise ValueError(f"geometry changed at {name}")
    selected = {}
    inputs = {}
    for packet in sorted(PACKETS.glob("*.json")):
        if not FAMILIES.fullmatch(packet.stem):
            continue
        receipt = json.loads(packet.with_name(packet.stem + "-receipt.json").read_text())
        expected = receipt.get("certificate_sha256", receipt.get("sha256"))
        if digest(packet) != expected:
            raise ValueError(f"packet digest mismatch for {packet.name}")
        roots = json.loads(packet.read_text())
        if set(roots) != {str(i) for i in receipt["roots"]}:
            raise ValueError(f"inconsistent simplex list in {packet.name}")
        inputs[packet.name] = expected
        for key in roots:
            i = int(key)
            if not (key == str(i) and 0 <= i < 1006):
                raise ValueError(f"invalid simplex {key}")
            if i in selected:
                raise ValueError(f"duplicate simplex {key}: {packet.name}, {selected[i].name}")
            selected[i] = packet
    if not {227, 361, 902} <= selected.keys():
        raise ValueError("reference simplices missing from the packet series")
    generated = RESULT / "sources"
    generated.mkdir(exist_ok=True)
    sources, rows = {}, {}
    for i, packet in sorted(selected.items()):
        if i % shards != shard:
            continue
        name = f"Root{i}"
        path = generated / (name + ".lean")
        result = subprocess.check_output(
            ["node", str(PACKETS / "lean/emit.cjs"), str(packet), str(i), str(path)], text=True
        )
        row = json.loads(result)
        if row["simplex"] != i or row["leaves"] <= 0 or row["internal"] != row["leaves"] - 1:
            raise ValueError(f"incomplete subdivision for simplex {i}")
        rows[i] = dict(row, packet=packet.name, source_sha256=digest(path))
        sources[name] = path
    if not sources:
        raise ValueError("empty kernel shard")
    manifest = {"worker_commit": os.environ["GITHUB_SHA"], "shard": shard, "shards": shards,
                "catalogue_size": len(selected), "geometry": GEOMETRY, "inputs": inputs, "roots": rows}
    (RESULT / "catalogue.json").write_text(json.dumps(manifest, indent=2) + "\n")
    check_modules(sources)


if __name__ == "__main__":
    main()
