"""Check all eight original modules in dependency order with the pinned Lean kernel."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

kernel, source = sys.argv[1:3]
binary = len(sys.argv) > 3 and sys.argv[3] == "binary"
root = Path("evidence").resolve()
stage = root / "src"
stage.mkdir(parents=True, exist_ok=True)
env = {**os.environ, "LEAN_PATH": str(stage)}
sources = {}
modules = "SparseHeightTags BinaryHeightMaximum BinaryHeightPair" if binary else "MixedRadixSidon MixedRadixRigidity ModulusBlocks PrimeCodeSidon CollisionWitness CollisionCoordinates SparseHeightTags SparseHeightRelations"
for module in modules.split():
    filename = module + ".lean"
    location = source + "/" + filename
    data = subprocess.check_output(["git", "show", "HEAD:" + location])
    (stage / filename).write_bytes(data)
    sources[filename] = hashlib.sha256(data).hexdigest()
    args = [kernel, "-j2", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", module + ".olean", filename]
    result = subprocess.run(args, cwd=stage, env=env, capture_output=True)
    (root / (module + ".stdout")).write_bytes(result.stdout)
    (root / (module + ".stderr")).write_bytes(result.stderr)
    (root / (module + ".command")).write_text(subprocess.list2cmdline(args))
    (root / (module + ".exit")).write_text(str(result.returncode))
    print(module, result.returncode, flush=True)
    sys.stdout.buffer.write(result.stdout + result.stderr)
    sys.stdout.buffer.flush()
    result.check_returncode()
    if b"sorryAx" in result.stdout or b"sorryAx" in result.stderr:
        raise ValueError(module + " failed axiom audit")
    if module in ("SparseHeightRelations", "BinaryHeightMaximum", "BinaryHeightPair"):
        messages = [json.loads(line)["data"] for line in result.stdout.splitlines() if line.strip()]
        namespace, names = {"BinaryHeightMaximum": ("BinaryHeight", ["max_height", "half_word"]),
                            "BinaryHeightPair": ("BinaryHeight", ["pair_iff"]),
                            "SparseHeightRelations": ("HeightTags", ["collision_reflects", "collision_iff"])}[module]
        for theorem in names:
            relevant = [line for line in messages if namespace + "." + theorem + "'" in line]
            assert len(relevant) == 1, (theorem, relevant)
            deps = re.search(r"depends on axioms: \[(.*?)\]", relevant[0]).group(1)
            assert set(deps.split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}
(root / "sources.json").write_text(json.dumps(sources, indent=2))
for obj in stage.glob("*.olean"):
    obj.unlink()
