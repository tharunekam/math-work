"""Prove one six-site source catalogue against the unmodified CentralFibre semantics."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
worker = here.parents[3]
sys.path.insert(0, str(worker / "boundary"))
from check_positive_fibre_resolution import prepare, check_case

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("build", type=Path)
parser.add_argument("prior", type=Path)
parser.add_argument("compiler", type=Path)
parser.add_argument("core", type=int)
args = parser.parse_args()
build = args.build.resolve()
build.mkdir(parents=True, exist_ok=True)
assert not any(build.iterdir())
rows = [row for filename in sorted(here.parent.glob("part-*.json"))
        for row in json.loads(filename.read_bytes())["rows"]]
assert len(rows) == 78 and len({row["core"] for row in rows}) == 78
expected = next(row for row in rows if row["core"] == args.core)
stock, compiler = prepare(build, args.prior.resolve(), args.compiler.resolve())
case = check_case(build, stock, "c" + str(args.core), here / "data")
assert case["demand"] == 21 and case["core"] == args.core
assert case["completions"] == expected["left21"]
target = case["namespace"] + ".alternatives"
axioms = stock.audit(build, case["module"] + "Audit", [(case["module"], target)])
assert set(axioms) == {target}
receipt = {"source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
           "compiler": compiler, "case": case, "axioms": axioms, "exit_status": 0}
for suffix in [".lean", ".olean"]:
    data = (build / (case["module"] + suffix)).read_bytes()
    receipt[suffix[1:] + "_sha256"] = hashlib.sha256(data).hexdigest()
(build / (case["module"] + "-receipt.json")).write_text(json.dumps(receipt, indent=2) + "\n")
print("W382_SOURCE_CATALOGUE " + json.dumps(receipt), flush=True)
