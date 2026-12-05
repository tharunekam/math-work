"""Build and independently kernel-check every packing block and both sharp examples."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import BASE, COMPILER, PIN, audit, kernel
from packing import EXTREMIZERS, render

source, build = map(lambda p: Path(p).resolve(), sys.argv[1:])
build.mkdir(exist_ok=True)
version = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
assert COMPILER in version

for name in ["IntervalSearch", "PackingCheck", "SpanBounds", "Extrema"]:
    path, blob = BASE[name]
    origin = source / path
    assert subprocess.check_output(["git", "hash-object", origin], text=True).strip() == blob
    shutil.copyfile(origin, build / (name + ".lean"))
    kernel(build, name)
for name in ["FiberBound", "ParityWitnesses"]:
    shutil.copyfile(HERE / (name + ".lean"), build / (name + ".lean"))
    kernel(build, name)

expected = json.loads((HERE / "packing-manifest.json").read_text())
declarations = [("ParityWitnesses", "Erdos142Interval90.Fibers.sharp0"),
                ("ParityWitnesses", "Erdos142Interval90.Fibers.sharp1")]
for i, m in enumerate(EXTREMIZERS):
    actual = render(i, m, build)
    assert actual == expected["cases"][i]
    root = actual["modules"][-1]
    for name in actual["modules"]:
        f = name + ".lean"
        assert sha256((build / f).read_bytes()).hexdigest() == expected["sources"][f]
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda name: kernel(build, name), actual["modules"][:-1]))
    kernel(build, root)
    declarations.append((root, "Erdos142Interval90.Fibers." + root + ".upper"))
print(json.dumps(audit(build, "CheckFibers", declarations), indent=2))
(build / "compiler.txt").write_text(version + "\n")
