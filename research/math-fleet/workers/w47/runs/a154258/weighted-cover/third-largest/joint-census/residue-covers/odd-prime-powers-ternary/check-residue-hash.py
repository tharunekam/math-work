#!/usr/bin/env python3
"""Recompute every stored canonical-residue bucket maximum with the GMP executable."""
import hashlib
import json
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent
binary = str(pathlib.Path(sys.argv[1]).resolve())
digest = hashlib.sha256()
count = 0
filenames = sys.argv[2:] or ["seven-residue-caps.json", "eleven-residue-caps.json"]
for filename in filenames:
    groups = json.loads((root / filename).read_text())
    for period, group in sorted(groups.items(), key=lambda pair: int(pair[0])):
        width = group["d"]
        for prime, even, odd in group["rows"]:
            line = subprocess.check_output([binary, str(width), "21", prime], text=True)
            expected = f"{width} 21 {prime} {even} {odd}\n"
            if line != expected:
                raise ValueError(f"period {period}, expected {expected!r}, received {line!r}")
            digest.update(line.encode("ascii"))
            print(filename, period, line, end="", flush=True)
            count += 1
print(f"Matched {count} recorded field histograms. Output SHA-256 {digest.hexdigest()}")
