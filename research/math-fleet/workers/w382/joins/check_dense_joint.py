"""Check the accepted 22-, 23-, and 24-point results in one ordinary Lean environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil

from check_thinning42 import HERE, WORKER, configure, ensure
from join_verified40 import dense, fibre, recovered23

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("phase", choices=("dense", "complete"))
parser.add_argument("build", type=Path)
parser.add_argument("pair", type=Path)
parser.add_argument("prior", type=Path)
parser.add_argument("compiler", type=Path)
args = parser.parse_args()
build, pair, prior = (p.resolve() for p in [args.build, args.pair, args.prior])
build.mkdir(parents=True, exist_ok=True)
stock, compiler = configure(args.compiler.resolve())
pins = json.loads((HERE / "dense-joint-pins.json").read_bytes())
namespace = "Erdos142Interval90."
pair_modules = [("DensePhysical23Upper", namespace + "DensePopulation.P23.upperRecovered"),
                ("DensePhysical24Complete", namespace + "DensePopulation.P24.upper")]
pair_modules += [("DensePair23And24", namespace + "DenseFinish." + name) for name in
                 ["upper_of_at_least_twenty_three", "upper_of_dense_either"]]
if args.phase == "dense":
    assert build == pair and not any(build.iterdir())
    base = fibre(pins["fibre21"], "base", "fibre21-base", "fibre21-base", build, kind="base")
    assert base["pilot"]["words"] == 6 and base["pilot"]["front_nodes"] == 14743
    dense(pins["dense"], 24, build)
    assert recovered23(build) == pair_modules[0][1]
    ensure(stock, build, prior, "DenseCaseFinish")
    ensure(stock, build, prior, "DensePair23And24")
    targets = pair_modules
else:
    assert pair != build
    old = json.loads((pair / "dense-joint-dense.json").read_bytes())
    assert old["commit"] == os.environ["GITHUB_SHA"] and old["exit_status"] == 0
    assert set(old["axioms"]) == {name for _,name in pair_modules}
    assert (build / "Erdos142Upper42.lean").read_bytes() == (WORKER / "checker/global42/Erdos142Upper42.lean").read_bytes()
    assert (build / "Erdos142Upper42.olean").is_file()
    for source in sorted(pair.glob("*.lean")):
        obj = source.with_suffix(".olean")
        if not obj.exists():
            continue
        target = build / source.name
        if target.exists():
            assert target.read_bytes() == source.read_bytes(), source.name
        else:
            shutil.copyfile(source, target)
        if not (build / obj.name).exists():
            shutil.copyfile(obj, build / obj.name)
    ensure(stock, build, prior, "OnlyPopulation21")
    targets = pair_modules + [("Erdos142Upper42", namespace + "DenseHalves.Global42.exact_twenty_two")]
    targets += [("OnlyPopulation21", namespace + "DenseFinish." + name) for name in
                ["upper_of_at_least_twenty_two", "remaining_populations", "sharp_bound_iff_population_twenty_one"]]
axioms = stock.audit(build, "AuditDenseJoint" + args.phase.capitalize(), targets)
assert set(axioms) == {name for _,name in targets}
report = {"compiler": compiler, "commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "phase": args.phase, "origins": pins, "recovered23": 16047070439,
          "axioms": axioms, "exit_status": 0, "unconditional_global_40": False}
report["modules"] = {
    m: {suffix: hashlib.sha256((build / (m + suffix)).read_bytes()).hexdigest()
        for suffix in (".lean", ".olean")} for m, _ in targets}
(build / ("dense-joint-" + args.phase + ".json")).write_text(json.dumps(report, indent=2) + "\n")
print("W382_DENSE_JOINT " + json.dumps(report), flush=True)
