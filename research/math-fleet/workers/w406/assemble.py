"""Assemble the recovered prime-43 proof with the original dependency resolver."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile


def load_script(name, source):
    spec = importlib.util.spec_from_file_location(name, source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build(workers, output):
    old = workers / "w114"
    new = workers / "w406"
    development = old / "runs/20261205-erdos1052-43-certificate/development"
    assembler = load_script("original_w114_assembler", old / "checker/assemble.py")
    positive = load_script("w406_positive_staging", new / "positive/prepare.py")
    with tempfile.TemporaryDirectory() as scratch:
        staged = Path(scratch) / "development"
        shutil.copytree(development, staged)
        for path in sorted((new / "zero/modules").glob("*.lean")):
            if not (development / path.name).is_file():
                raise ValueError(f"unknown original zero module {path.name}")
            shutil.copyfile(path, staged / path.name)
        shutil.copyfile(new / "zero/cuts/SplitFirstCut.lean", staged / "SplitFirstCut.lean")
        for name in ("PositiveCheck", "PositiveSelections"):
            path = staged / (name + ".lean")
            path.write_text(positive.patch_positive(path.read_text(), name == "PositiveSelections"))
        comparator = (new / "positive/ProofSort.lean").read_text()
        if not comparator.startswith("import Std\n"):
            raise ValueError("inspect the proof sort imports before rebuilding")
        (staged / "ProofSort.lean").write_text(
            "import " + assembler.REQUIRED + "\n" + comparator.removeprefix("import Std\n")
        )
        # W114's assembler traverses file imports in its own directory. Only the
        # module import paths change; the names and bodies of the W406 lemmas stay intact.
        for path in staged.glob("*.lean"):
            content = path.read_text()
            rewritten = content.replace("import MathFleet.W406.ProofSort\n",
                                        "import MathFleet.W114.ProofSort\n")
            if rewritten != content:
                path.write_text(rewritten)
        source, modules = assembler.assemble(staged, "Final", streaming=True)
    if source.count("theorem OMA.solution : ") != 1 or source.count("namespace MathFleet.W406.ProofSort") != 1:
        raise ValueError("final theorem or its computational sort is missing or duplicated")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(source)
    data = source.encode()
    return {
        "target": output.name, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
        "blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest(),
        "module_order": modules,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workers", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.workers.resolve(), args.output), indent=2))
