"""Generate the 101 and 103 Lean modules from the existing checked-weight proof templates."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent

def prepare(output, cutoffs):
    source = HERE.parent / "weighted-89-97" / "prepare-stock.py"
    spec = importlib.util.spec_from_file_location("jacobsthal_weighted_templates", source)
    templates = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(templates)
    # The templates are shared with ranks 23–25; this directory supplies the new integer data.
    templates.HERE = HERE
    output.mkdir(parents=True, exist_ok=False)
    support = output / "weighted-cover"
    support.mkdir()
    for name in ("WeightedCapacity.lean", "WeightPacked.lean"):
        shutil.copyfile(HERE.parent / "weighted-cover" / name, support / name)
    lower = json.loads((HERE / "lower.json").read_text(encoding="utf-8"))
    for p in cutoffs:
        case = lower[str(p)]
        replay = json.loads((HERE / f"integer-replay-{p}.json").read_text(encoding="utf-8"))
        expected = {"width": case["width"], "primes": case["odd_primes"], "labels": case["labels"],
                    "lower_endpoints": [0, case["width"] + 1], "leaves": replay["leaves"],
                    "weight_sha256": replay["sha256"]}
        templates.prepare(output, p, expected)
        canonical = output / f"weighted-{p}" / f"Canonical{p}.lean"
        ordinal = {101: "twenty-sixth", 103: "twenty-seventh"}[p]
        text = canonical.read_text(encoding="utf-8")
        assert text.count("twenty-fifth prime") == 1
        canonical.write_text(text.replace("twenty-fifth prime", ordinal + " prime"), encoding="utf-8")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("cutoffs", type=int, choices=[101, 103], nargs="+")
    args = parser.parse_args()
    prepare(args.output.resolve(), args.cutoffs)
