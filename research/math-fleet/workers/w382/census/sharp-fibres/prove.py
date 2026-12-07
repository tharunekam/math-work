"""Replay both untrusted resolution traces for one sharp fibre and prove its maximum."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
worker = here.parents[1]
sys.path.insert(0, str(worker/"boundary"))
from check_positive_fibre_resolution import check_case, prepare

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("build", type=Path)
p.add_argument("prior", type=Path)
p.add_argument("compiler", type=Path)
p.add_argument("core", type=int, choices=[32588899680539, 23779921756443])
args = p.parse_args()
build = args.build.resolve()
assert not any(build.glob("*.olean")), "Use an empty build directory"
stock, version = prepare(build, args.prior.resolve(), args.compiler.resolve())
core = args.core
raw = json.loads((here/"independent-enumeration.json").read_bytes())
expected = next(row["words"] for row in raw["independent_prefix_enumerations"]
                if row["right_word"] == core)
cases = []
for tag, demand, words in [("r",20,[]), ("e",19,[row["word"] for row in expected])]:
    identifier = tag+str(core)
    source = json.loads((here/"data"/(identifier+".json")).read_bytes())
    assert source["core"] == core and source["demand"] == demand and source["completions"] == words
    case = check_case(build, stock, identifier, here/"data")
    assert case["core"] == core and case["demand"] == demand and case["completions"] == words
    cases.append(case)

# Reuse objects produced by this build. Recursively compile the few extra
# local imports, including TruthSelections if it was absent from the first closure.
folders = [here, worker/"lean", worker/"boundary", worker/"census",
           worker/"census/balanced21/border-kernel"]
def compile_extra(module):
    if module == "Std" or (build/(module+".olean")).is_file():
        return
    path = build/(module+".lean")
    if module in stock.BASE:
        _, source = stock.pinned_input(module, args.prior.resolve())
    else:
        candidates = [folder/path.name for folder in folders if (folder/path.name).is_file()]
        assert candidates, module
        source = candidates[0].read_bytes()
        assert all(p.read_bytes()==source for p in candidates), module
    if path.exists():
        assert path.read_bytes()==source, module
    else:
        path.write_bytes(source)
    for dep in stock.imports(path):
        compile_extra(dep)
    stock.kernel(build,module)
    print("W382_SHARP_KERNEL "+json.dumps({"module":module,
          "source_sha256":hashlib.sha256(source).hexdigest(),
          "object_sha256":hashlib.sha256(path.with_suffix(".olean").read_bytes()).hexdigest(),
          "exit_status":0}), flush=True)

compile_extra("SharpFibre"+str(core))
if core == 23779921756443:
    family = json.loads((here/"entire-family.json").read_bytes())
    for dense in family["dense_right_classifications"]:
        identifier = "d"+str(dense["right"])
        source = json.loads((here/"data"/(identifier+".json")).read_bytes())
        assert source["core"] == dense["right"] and source["demand"] == 18
        assert source["completions"] == dense["left"]
        result = check_case(build,stock,identifier,here/"data")
        assert result["core"] == dense["right"] and result["completions"] == dense["left"]
        cases.append(result)
    compile_extra("EntireSharpFamily")
module = "SharpFibre"+str(core)
ns = "Erdos142Interval90.SharpFibre.C"+str(core)
targets = [(case["module"],case["namespace"]+".alternatives") for case in cases]
targets += [("SharpFibre","Erdos142Interval90.SharpFibre."+name) for name in
            ("below_of_empty","mask_of_alternatives","right_of_mask","count_of_mask")]
targets += [(module,ns+"."+name) for name in ("upper","maximizing_masks","attained")]
if core == 32588899680539:
    targets.append((module,ns+".exact_fibre"))
if core == 23779921756443:
    targets += [("PhysicalChoices","Erdos142Interval90.PhysicalChoices."+name)
                for name in ("compatible_of_present","patterns_cover","choices_cover")]
    targets += [("EntireSharpFamily","Erdos142Interval90.SharpFibre.EntireFamily."+name)
                for name in ("whole_interval","attained")]
reports = stock.audit(build,"Audit"+module,targets)
assert set(reports) == {name for _,name in targets}
receipt = {
    "worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
    "core":core,"core_population":core.bit_count(),"maximum_left":19,"maximizers":expected,
    "cases":cases,"axioms":reports,"exit_status":0,"global_upper_40_kernel_accepted":False,
}
if core == 23779921756443:
    receipt["whole_board_maximum"] = 40
    receipt["whole_board_maximizers"] = family["witnesses"]
(build/(module+".receipt.json")).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print("W382_SHARP_COMPLETE "+json.dumps(receipt),flush=True)
