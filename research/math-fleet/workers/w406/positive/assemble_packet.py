"""Build one compact W406 proof file using W114's original single-file assembler."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import tempfile

from prepare import patch_positive
from prepare_packed import compact_overlay

def original_assembler(workers):
    location = workers / "w114/checker/assemble.py"
    spec = importlib.util.spec_from_file_location("w114_original_assembler", location)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def build(workers, output):
    assembler = original_assembler(workers)
    old = workers / "w114/runs/20261205-erdos1052-43-certificate/development"
    new = workers / "w406"
    with tempfile.TemporaryDirectory() as work:
        staged = Path(work) / "development"
        shutil.copytree(old, staged)
        # Preserve the same zero overlays selected by the original W406 assembler.
        for file in sorted((new / "zero/modules").glob("*.lean")):
            if not (old / file.name).is_file():
                raise ValueError(f"unknown original zero module {file.name}")
            shutil.copyfile(file, staged / file.name)
        split = new / "zero/cuts/SplitFirstCut.lean"
        shutil.copyfile(split, staged / split.name)
        for name in ("PositiveCheck", "PositiveSelections"):
            path = staged / (name + ".lean")
            path.write_text(patch_positive(path.read_text(), name == "PositiveSelections"))
        proof_sort = (new / "positive/ProofSort.lean").read_text()
        if not proof_sort.startswith("import Std\n"):
            raise ValueError("unexpected ProofSort import")
        (staged / "ProofSort.lean").write_text("import " + assembler.REQUIRED + "\n" + proof_sort.removeprefix("import Std\n"))
        compact_overlay(staged, workers)
        # The original assembler indexes local file dependencies under W114.
        for file in staged.glob("*.lean"):
            source = file.read_text()
            updated = re.sub(r"^import MathFleet\.W406\.", "import MathFleet.W114.", source, flags=re.MULTILINE)
            if source != updated:
                file.write_text(updated)
        source, modules = assembler.assemble(staged, "Final", streaming=True)
    if source.count("theorem OMA.solution : ") != 1:
        raise ValueError("unexpected number of canonical solutions")
    for required in ("namespace MathFleet.W406.PositiveReflection", "namespace MathFleet.W114.Forest47",
                     "theorem verifyMixedChunk ", "theorem finish43 "):
        if source.count(required) != 1:
            raise ValueError(f"missing or duplicate compact dependency: {required}")
    data = source.encode()
    output.parent.mkdir(exist_ok=True, parents=True)
    output.write_bytes(data)
    return {"target": output.name, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
            "module_order": modules, "certificate": "W114 mixed packet with W406 positive arithmetic"}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workers", type=Path, help="research/math-fleet/workers in the W406 checkout")
    p.add_argument("output", type=Path)
    args = p.parse_args()
    print(json.dumps(build(args.workers.resolve(), args.output.resolve()), indent=2))
