"""Verify the extremal primes by exact Lucas tests and the two universal Fibonacci-index bounds."""
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import sys

packet, scratch = (Path(x).resolve() for x in sys.argv[1:])
source, build = scratch / "src", scratch / "build"
source.mkdir(parents=True, exist_ok=True)
for p in packet.glob("*.lean"):
    shutil.copy2(p, source / p.name)
sieve = packet.parent
shutil.copy2(sieve / "kernel/SquareCertificate.lean", source)
shutil.copy2(sieve.parent.parent / "consecutive-shifts/prefix-maximum/seven-primes/PrattCore.lean", source)
table = scratch / "coordinates.txt"
archives = sorted((packet / "menus").glob("coordinate-menus.xz.part-*"))
with table.open("wb") as target:
    target.write(lzma.decompress(b"".join(p.read_bytes() for p in archives)))
if hashlib.sha256(table.read_bytes()).hexdigest() != "62f41573992e28e937c6f07127bcd2317f6b735deea88cf8164561038e1e63e6":
    raise RuntimeError("Coordinate menu input differs from the pinned dataset")

def run(*parts):
    subprocess.run([str(p) for p in parts], check=True)

# Verify the small standalone primality graph before generating any other modules.
run(sys.executable, packet / "replay_native.py", source, build, "SunExtremalLucas")
run(sys.executable, packet / "emit_mask_dictionary.py", table, source)
run(sys.executable, packet / "emit_below_extremum.py", packet / "below-only-distance.json", source)
run(sys.executable, packet / "replay_native.py", source, build, "SunMathlibExtrema")
for name in ("SunExtremalLucas", "SunMathlibExtrema"):
    receipt = json.loads((build / (name + ".receipt.json")).read_bytes())
    assert receipt["exit"] == 0 and receipt["stdout"] and "sorryAx" not in receipt["stdout"]
    print(receipt["stdout"], end="")
