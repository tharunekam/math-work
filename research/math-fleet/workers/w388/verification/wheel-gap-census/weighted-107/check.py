"""Verify Y(107) and optionally generate its stock Lean proof sources."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent

def import_from(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def check():
    verifier = import_from("verify_integer_cover", CENSUS / "weighted-101-103" / "verify.py")
    verifier.HERE = HERE
    verifier.verify(107)
    actual = json.loads((HERE / "verified-107.json").read_text(encoding="utf-8"))
    expected = json.loads((HERE / "integer-replay-107.json").read_text(encoding="utf-8"))
    for key in ("cutoff", "width", "firstImpossible", "roots", "internal", "leaves",
                "maxDepth", "coefficientSlots", "minMargin", "maxMargin", "sha256"):
        assert actual[key] == expected[key], key
    assert actual["nonzero"] == expected["positiveWeights"]
    return expected

def prepare(output, replay):
    templates = import_from("weighted_templates", CENSUS / "weighted-89-97" / "prepare-stock.py")
    templates.HERE = HERE
    case = json.loads((HERE / "lower.json").read_text(encoding="utf-8"))["107"]
    output.mkdir(parents=True, exist_ok=False)
    support = output / "weighted-cover"
    support.mkdir()
    for name in ("WeightPacked.lean", "WeightedCapacity.lean"):
        shutil.copyfile(CENSUS / "weighted-cover" / name, support / name)
    templates.prepare(output, 107, {
        "width": case["width"], "primes": case["odd_primes"], "labels": case["labels"],
        "lower_endpoints": [0, 300], "leaves": replay["leaves"], "weight_sha256": replay["sha256"]
    })
    source = output / "weighted-107" / "Canonical107.lean"
    text = source.read_text(encoding="utf-8")
    assert text.count("twenty-fifth prime") == 1
    source.write_text(text.replace("twenty-fifth prime", "twenty-eighth prime"), encoding="utf-8")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    replay = check()
    if args.generate:
        prepare(args.generate.resolve(), replay)
