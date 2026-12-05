#!/usr/bin/env python3
"""Build the identical determinant census with every exception printed."""
from hashlib import sha256
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
source = (here / "order11_audit.cpp").read_bytes()
assert sha256(source).hexdigest() == "f11025fff7dae0d00f76313a43f7f4ddfa84619721a67b1d4e70fa05d6fa62e7"
guard = b"if (histogram[absolute] <= 4) {"
assert source.count(guard) == 1
expanded = source.replace(guard, b"{")
target = here / "replay_all.cpp"
target.write_bytes(expanded)
subprocess.run(["g++", "-std=c++20", "-O3", str(target), "-o", str(here / "replay_all")], check=True)
print(sha256(expanded).hexdigest())
