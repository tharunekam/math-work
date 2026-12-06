"""Materialize the sealed Lean sources for the complete width-60 table."""
import json
import re
import sys
from pathlib import Path

src, out = map(Path, sys.argv[1:])
bank = json.loads(src.read_bytes())
blocks = bank["modules"]
leaves = [f"W51EvenWall60Block{i:03d}" for i in range(256)]
groups = [f"W51EvenWall60Group{i:02d}" for i in range(8)]
assert (bank["width"], bank["prefix_bits"], bank["lane_bits"], bank["chunk_count"]) == (60, 30, 18, 4096)
assert (bank["chunks_per_leaf"], bank["groups"]) == (16, 8)
assert set(blocks) == set(leaves + groups + ["W51EvenWall60Table"])
for index, name in enumerate(leaves):
    body = blocks[name]
    assert re.findall(r"^import (\w+)$", body, re.M) == ["W51EvenWall60Blocks"]
    assert f"theorem checked : Chunks {16*index} 16 :=" in body
    assert f"block_of_fin {16*index} 16 (by decide +kernel)" in body
for index, name in enumerate(groups):
    assert re.findall(r"^import (\w+)$", blocks[name], re.M) == leaves[32*index:32*index+32]
    assert f"theorem checked : Chunks {512*index} 512 :=" in blocks[name]
assert re.findall(r"^import (\w+)$", blocks["W51EvenWall60Table"], re.M) == groups
for name, body in blocks.items():
    dst = out / (name + ".lean")
    assert not dst.exists() or dst.read_bytes() == body.encode("utf-8"), dst
    dst.write_bytes(body.encode("utf-8"))
print(f"Materialized {len(blocks)} exact sources for {bank['chunk_count']} consecutive chunks.")
