"""Replay the exact modulo-nine Hall distance and predecessor certificate."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import zlib

p = argparse.ArgumentParser()
p.add_argument("lean", type=Path)
p.add_argument("workdir", type=Path)
a = p.parse_args()
binary = a.lean.resolve()
target = a.workdir.resolve()
target.mkdir(exist_ok=True, parents=True)
objects = target / "objects"
objects.mkdir(exist_ok=True)
receipt = json.loads(Path(__file__).with_name("hall-nine-stock.json").read_text())
digest = lambda b: hashlib.sha256(b).hexdigest()
assert digest(binary.read_bytes()) == receipt["compiler_sha256"]
bundle = receipt["source_bundle"]
data = zlib.decompress(base64.b64decode(bundle["data"]))
assert len(data) == bundle["bytes"] and digest(data) == bundle["sha256"]
sources = json.loads(data)
env = dict(os.environ, LEAN_PATH=str(objects), MALLOC_ARENA_MAX="1")
for name in receipt["order"]:
    source = target / (name + ".lean")
    source.write_bytes(sources[name].encode())
    assert digest(source.read_bytes()) == receipt["sources_sha256"][name]
    obj = objects / (name + ".olean")
    run = subprocess.run([str(binary), "-j1", "-M350", "-DwarningAsError=true",
                          "-R", str(target), "-o", str(obj), str(source)],
                         env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    assert obj.stat().st_size > 0
    assert "sorryAx" not in run.stdout.decode()
    if name in receipt["logs"]:
        assert run.stdout.decode().strip().splitlines() == receipt["logs"][name]
    print(name, digest(obj.read_bytes()))
