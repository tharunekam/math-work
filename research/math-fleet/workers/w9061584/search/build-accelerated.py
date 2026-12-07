#!/usr/bin/env python3
"""Assemble W84's expanded-witness, paged-prime, sixteen-prime-gcd Lean backend."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="W84 formal directory containing W9061584")
parser.add_argument("destination", type=Path, help="separate numerical backend project directory")
args = parser.parse_args()
source = args.source.resolve()
destination = args.destination.resolve()
if source == destination or source in destination.parents:
    parser.error("use an independent output directory outside the baseline formal project")
here = Path(__file__).resolve().parent
manifest = json.loads((here / "accelerated" / "manifest.json").read_text())
if not (source / "W9061584" / "Evaluator.lean").is_file():
    parser.error("source must contain W9061584/Evaluator.lean")
destination.mkdir(parents=True, exist_ok=True)
with TemporaryDirectory(prefix="w84-math-") as scratch:
    expanded = Path(scratch) / "expanded"
    stride = Path(scratch) / "stride"
    combined = Path(scratch) / "combined"
    subprocess.run(["node", here / "build-expanded.mjs", source / "W9061584", expanded],check=True)
    subprocess.run([sys.executable, here / "stride" / "make-backend.py",expanded,stride],check=True)
    subprocess.run([sys.executable, here / "pack-primes.py",stride,combined],check=True)
    for filename, expected in manifest["overlay_sha256"].items():
        content = (combined / filename).read_bytes()
        if sha256(content).hexdigest() != expected:
            raise ValueError(f"regenerated module differs from manifest: {filename}")
        if content != (here / "accelerated" / filename).read_bytes():
            raise ValueError(f"retained module differs from regeneration: {filename}")
    for p in source.glob("*.lean"):
        shutil.copyfile(p, destination / p.name)
    out = destination / "W9061584"
    out.mkdir(exist_ok=True)
    for p in combined.glob("*.lean"):
        shutil.copyfile(p, out / p.name)
print("Reproduced all eight numerical and soundness overlays against manifest SHA-256 digests.")
for mod in manifest["verification_order"]:
    print(mod)
