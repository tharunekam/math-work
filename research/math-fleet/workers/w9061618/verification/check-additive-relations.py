"""Check the current Git-blob sources and their transitive Lean-core dependencies."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

kernel, source = sys.argv[1:3]
binary = len(sys.argv) > 3 and sys.argv[3] == "binary"
common = ["MixedRadixSidon","MixedRadixRigidity","ModulusBlocks","PrimeCodeSidon","CollisionWitness","CollisionCoordinates"]
modules = ["SparseHeightTags","BinaryHeightMaximum","BinaryHeightCost","BinaryHeightPair",*common,"BinaryHeightCoordinates"] if binary else [*common,"SparseHeightTags","SparseHeightRelations"]
checks = {
    "SparseHeightTags": ("HeightTags", ["unordered_of_tags","decode_pair"]),
    "BinaryHeightMaximum": ("BinaryHeight", ["max_height","half_word"]),
    "BinaryHeightCost": ("BinaryHeight", ["capacity_product","capacity_le"]),
    "BinaryHeightPair": ("BinaryHeight", ["pair_iff"]),
    "BinaryHeightCoordinates": ("BinaryHeight", ["recode_iff"]),
    "SparseHeightRelations": ("HeightTags", ["collision_reflects","collision_iff"]),
}
root = Path("evidence").resolve()
stage = root / "src"
stage.mkdir(parents=True, exist_ok=True)
env = {**os.environ, "LEAN_PATH": str(stage)}
sources, failed = {}, set()
for module in modules:
    filename = module + ".lean"
    data = subprocess.check_output(["git","show","HEAD:" + source + "/" + filename])
    (stage / filename).write_bytes(data)
    sources[filename] = hashlib.sha256(data).hexdigest()
    imports = set(re.findall(r"^import (\w+)$", data.decode(), re.M))
    if imports & failed:
        failed.add(module)
        missing = ", ".join(sorted(imports & failed))
        (root / (module+".skipped")).write_text(missing)
        print(module, "awaits", missing, flush=True)
        continue
    args = [kernel,"-j2","-DElab.async=false","-DwarningAsError=true","--json","-o",module+".olean",filename]
    result = subprocess.run(args,cwd=stage,env=env,capture_output=True)
    (root / (module+".stdout")).write_bytes(result.stdout)
    (root / (module+".stderr")).write_bytes(result.stderr)
    (root / (module+".command")).write_text(subprocess.list2cmdline(args))
    (root / (module+".exit")).write_text(str(result.returncode))
    print(module,result.returncode,flush=True)
    sys.stdout.buffer.write(result.stdout + result.stderr)
    sys.stdout.buffer.flush()
    if result.returncode or b"sorryAx" in result.stdout + result.stderr:
        failed.add(module)
        continue
    if module in checks:
        namespace, names = checks[module]
        results = [json.loads(line).get("data","") for line in result.stdout.splitlines() if line.strip()]
        for theorem in names:
            found = [row for row in results if namespace+"."+theorem+"'" in row]
            if len(found) != 1:
                failed.add(module)
                print(f"Missing axiom audit for {theorem}",flush=True)
                continue
            deps = re.search(r"depends on axioms: \[(.*?)\]",found[0])
            if "does not depend on any axioms" not in found[0] and not (deps and set(deps[1].split(", ")) <= {"propext","Quot.sound","Classical.choice"}):
                failed.add(module)
                print(f"Unexpected axiom audit for {theorem}",flush=True)
(root / "sources.json").write_text(json.dumps(sources,indent=2))
for obj in stage.glob("*.olean"):
    obj.unlink()
if failed:
    raise SystemExit("Failed or dependent modules: "+", ".join(sorted(failed)))
