"""Run disjoint native-kernel shards for the registered A214294 large nine-hole case."""
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

repo = Path.cwd()
worker = repo / "evidence/research/math-fleet/workers/w9061613"
loader = repo / "bootstrap/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
expected = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
if subprocess.check_output(["git", "hash-object", str(loader)], text=True).strip() != expected:
    raise ValueError("compiler bootstrap digest differs")
spec = importlib.util.spec_from_file_location("leancheck", loader)
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
stage = sys.argv[1]
shard = int(sys.argv[2]) if len(sys.argv) > 2 else 0
head = subprocess.check_output(["git", "-C", "evidence", "rev-parse", "HEAD"], text=True).strip()
if head != os.environ["GITHUB_SHA"]:
    raise ValueError("worker checkout does not match the workflow event")
check.TEMP = Path(os.environ["RUNNER_TEMP"]) / ("direct-" + stage + "-" + str(shard))
check.BUILD = check.TEMP / "build"
check.RESULT = repo / "results"
check.BUILD.mkdir(parents=True)
(check.RESULT / "sources").mkdir(parents=True)
(check.RESULT / "objects").mkdir()
lean = check.toolchain()
version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
if check.KERNEL not in version or "version 4.33.1" not in version:
    raise ValueError("unexpected Lean kernel")
report = {"head": head, "version": version, "stage": stage, "shard": shard, "modules": {}, "complete": False}
folder = worker / "nine/envelope"
mods = []
def import_objects(package, dependency_stage):
    manifest = json.loads((package / "objects.json").read_text(encoding="utf-8"))
    if manifest["head"] != head or manifest["version"] != version or manifest["stage"] != dependency_stage:
        raise ValueError("dependency receipt differs")
    for name, digest in manifest["objects"].items():
        source = package / "objects" / name
        if Path(name).name != name or sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError("dependency object digest differs")
        shutil.copyfile(source, check.BUILD / name)

if stage == "common":
    for name in ["RowScan","LabelledFrontier"]:
        mods.append((worker / "nine", name))
    for name in ["FrontierSeams","FrontierPaths","OrdinaryPatterns"]:
        mods.append((folder, name))
    mods.extend((folder, f"FrontierData{i:02d}") for i in range(33))
    mods.extend((folder, name) for name in ["FrontierDictionary","FrontierChecks","FrontierBlocks"])
elif stage == "direct":
    external = repo / "sector/research/math-fleet/workers/w9061613/signed-colors/finite18"
    mods.append((external, "SectorSearch"))
    branch = worker / "nine/direct"
    mods.append((branch, "CornerSearch"))
    mods.extend((branch, f"DoubleNodes{i:02d}") for i in range(27))
    mods.extend((branch, name) for name in ["DoubleData","DoubleShapes"])
    mods.extend((branch, f"DoubleRows{i}") for i in range(9))
    mods.append((branch, "DoubleAll"))
elif stage == "seventeen":
    external = repo / "sector/research/math-fleet/workers/w9061613/signed-colors/finite18"
    local = worker / "finite/side17"
    mods.append((external, "SectorSearch"))
    mods.extend((local,n) for n in ["SeventeenBox","SeventeenModel","SeventeenPotential","SeventeenSearch"])
    mods.append((local, f"SeventeenChecks{shard}"))
elif stage == "odd_diagonal":
    mods.extend((worker / "nine", n) for n in ["RowScan", "LabelledFrontier"])
    mods.append((worker / "nine/envelope", "FrontierSeams"))
    odd = worker / "ten/odd"
    mods.extend((odd, n) for n in ["OddException","ShallowData","ShallowDiagonal","DiagonalFilter"])
    mods.extend((odd / "checks", f"ShallowChecks{i:02d}") for i in range(17))
    mods.append((odd, "ShallowAll"))
elif stage == "triple_base":
    external = repo / "sector/research/math-fleet/workers/w9061613/signed-colors/finite18"
    direct = worker / "nine/direct"
    triples = worker / "ten/direct/triples/lean"
    narrow = worker / "ten/direct"
    mods.extend([(external, "SectorSearch"),(direct, "CornerSearch")])
    mods.extend((direct, f"DoubleNodes{i:02d}") for i in range(27))
    mods.append((direct, "DoubleData"))
    mods.append((narrow, "NinePairData"))
    mods.extend((narrow, f"NinePairRows{i}") for i in range(9))
    mods.append((narrow, "NinePairAll"))
    mods.extend((triples, f"TripleNodes{i:02d}") for i in range(27))
    mods.extend((triples, f"TripleRoots{i}") for i in range(9))
    mods.extend((triples, name) for name in ["TripleData", "TripleCoordinates"])
elif stage == "pages":
    import_objects(repo / "common", "common")
    mods.extend((folder / "pages", f"FrontierPage{i:02d}") for i in range(shard, 33, 8))
elif stage == "triple_pages":
    import_objects(repo / "common", "triple_base")
    triples = worker / "ten/direct/triples/lean"
    mods.extend((triples, f"TripleChecks{i:02d}") for i in range(shard,27,8))
elif stage == "triple_all":
    packages = repo / "incoming"
    import_objects(packages / "A214294-triple-base", "triple_base")
    for i in range(8):
        import_objects(packages / f"A214294-triple-pages-{i}", "triple_pages")
    mods.append((worker / "ten/direct/triples/lean", "TripleAll"))
else:
    raise ValueError("unknown verification phase")

objects = {}
for path, name in mods:
    src = path / (name + ".lean")
    text = src.read_text(encoding="utf-8")
    audits = [line.removeprefix("#print axioms ").strip() for line in text.splitlines()
              if line.startswith("#print axioms ")]
    shutil.copyfile(src, check.BUILD / src.name)
    check.compile_module(lean, name, audits, report)
    for compiled in sorted(check.BUILD.glob(name + ".olean*")):
        objects[compiled.name] = sha256(compiled.read_bytes()).hexdigest()
        shutil.copyfile(compiled, check.RESULT / "objects" / compiled.name)
report["complete"] = True
check.save(check.RESULT / "kernel.json", report)
check.save(check.RESULT / "objects.json", {
    "head": head, "version": version, "stage": stage, "shard": shard, "objects": objects
})
