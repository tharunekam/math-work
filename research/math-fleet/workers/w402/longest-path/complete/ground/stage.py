"""Build and bind all nineteen explicit decision modules to frozen source bytes."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys

worker = Path(__file__).resolve().parents[3]
here = Path(__file__).resolve().parent
output = Path(sys.argv[1]).resolve()
original = here.parent / "kernel/stage.py"
raw = original.read_bytes()
header = b"blob " + str(len(raw)).encode("ascii") + b"\0"
assert hashlib.sha1(header + raw).hexdigest() == "2a9a2169eb88464aeff0b78b97efca8074d3eda4"
subprocess.run([sys.executable, str(original), str(output)], check=True)
manifest_file = output / "local-balls/kernel-inputs.json"
manifest = json.loads(manifest_file.read_text())
manifest.pop("SmallWire")
with (output / "regeneration.json").open("wb") as log:
    subprocess.run(["node", str(here / "generate.mjs"), str(output)], stdout=log, check=True)
shutil.copyfile(here / "GroundInput.lean", output / "GroundInput.lean")
assert (here / "GroundFinal.lean").read_bytes() == (output / "GroundFinal.lean").read_bytes()
pins = json.loads((here / "source-pins.json").read_text())
names = [f"Ground{i:02d}" for i in range(3, 22)]

def check_input(name, dependencies, export):
    source = output / (name + ".lean")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if pins[name] != digest:
        raise ValueError("Ground source drift: " + name)
    manifest[name] = dict(path=source.name, sha256=digest, imports=dependencies,
                          exports=[export], timeout_seconds=1800)

check_input("GroundInput", ["PathMemo"], "W402.LongestPath.Ground.exists_of_complete")
for name in names:
    check_input(name, ["GroundInput"], "W402.LongestPath." + name + ".checked")
check_input("GroundFinal", ["PathFinal", "GroundInput", *names], "W402.LongestPath.bounded_two_defects")
manifest_file.write_text(json.dumps(manifest, indent=2) + "\n")
