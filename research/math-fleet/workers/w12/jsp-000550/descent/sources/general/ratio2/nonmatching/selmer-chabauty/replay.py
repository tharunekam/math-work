"""Rebuild the local Kummer source coordinates, then run the dyadic certificate."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
ratio = here.parents[1]
lane = ratio.parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--gp", required=True)
gp = Path(parser.parse_args().gp).resolve()
masks = [3654144, 9003468, 15016040, 13975888, 6701212, 8404992]
rows = []
for line in (lane / "search2/ratio2-steinberg-arithmetic/selmer-local/elliptic_places.jsonl").read_text().splitlines():
    row = json.loads(line)
    if row[:2] == [2, 2]:
        rows.append(row)
assert [row[2] for row in rows] == [1, 2]
witness_coords = []
for row in rows:
    image, generator_images = row[-2:]
    target = 0
    for bit, value in enumerate(generator_images):
        if (masks[-1] >> bit) & 1:
            target ^= value
    basis = {}
    for j, x in enumerate(image):
        c = 1 << j
        while x.bit_length() in basis:
            y, b = basis[x.bit_length()]
            x, c = x ^ y, c ^ b
        assert x
        basis[x.bit_length()] = x, c
    c = 0
    while target:
        a, b = basis[target.bit_length()]
        target, c = target ^ a, c ^ b
    witness_coords.append(c)
assert witness_coords == [2872, 15]
pts = []
for line in (ratio / "field36-work/halves.txt").read_text().splitlines():
    if line.startswith("COORD [2,"):
        pts.append(json.loads(line[6:]))
assert [p[1] for p in pts] == [1, 2, 5, 9, 16]
with tempfile.TemporaryDirectory() as tmp:
    controls = Path(tmp) / "input.gp"
    controls.write_text("rawPts=" + json.dumps([p[2:] for p in pts]) + ";bCoords=" + json.dumps(witness_coords) + ";\n")
    env = dict(os.environ)
    lib = gp.parent.parent / "lib/x86_64-linux-gnu"
    if lib.is_dir():
        env["LD_LIBRARY_PATH"] = str(lib) + ":" + env.get("LD_LIBRARY_PATH", "")
    files = [ratio / "classes.gp", ratio / "pair.gp", ratio / "matching-descent/dyadic_witnesses.gp",
             controls, here / "local_log.gp", here / "disks.gp"]
    result = subprocess.run([str(gp), "-q", "-s", "800M", *map(str, files)], env=env, text=True, capture_output=True)
    if result.returncode or result.stderr or "CONDITIONAL EXCLUSION VERIFIED" not in result.stdout:
        raise SystemExit(result.stdout + result.stderr)
    print("\n".join(line for line in result.stdout.splitlines() if line.startswith("SC ")))
