"""Stage W406's kernel-reducible sort in the pinned W114 one-step development."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

W114 = "65636a5254d440b7e5af90fe02a3531c0cb5b653"
UPSTREAM = "7426aa3819b95b23ad41b2f08ecc3f65b01fc9a8"
RUN = Path("research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate")
SORT = "MathFleet.W406.ProofSort"

def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"expected exactly one occurrence of {before!r}")
    return source.replace(before, after)

def patch_positive(source, selections):
    source = "import " + SORT + "\n" + source
    source = replace_once(source, "(y :: a.2).mergeSort Nat.ble", SORT + ".sort Nat.ble (y :: a.2)")
    source = replace_once(source, "out.mergeSort (fun u v => Nat.ble u.1 v.1)",
                          SORT + ".sort (fun u v => Nat.ble u.1 v.1) out")
    if selections:
        source = replace_once(source, "(y::vs).mergeSort Nat.ble", SORT + ".sort Nat.ble (y::vs)")
        source = replace_once(source, "simp only [List.mem_mergeSort]", "simp only [" + SORT + ".mem_sort]")
    return source

def prepare(evidence):
    actual = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
    if actual != W114:
        raise ValueError(f"expected W114 {W114}, found {actual}")
    dev = evidence / RUN / "development"
    src = Path(__file__).resolve().parent
    for name in ("ProofSort", "PositiveOneStep"):
        shutil.copyfile(src / (name + ".lean"), dev / (name + ".lean"))
    for name in ("PositiveCheck", "PositiveSelections"):
        path = dev / (name + ".lean")
        path.write_text(patch_positive(path.read_text(), name == "PositiveSelections"))
    modules = []
    def add(name, *, w406=False, axioms=()):
        namespace = "MathFleet.W406." if w406 else "MathFleet.W114."
        modules.append({"name": namespace + name, "path": str(RUN / "development" / (name + ".lean")),
                        "axioms": [namespace + t for t in axioms]})
    add("ProofSort", w406=True, axioms=("ProofSort.sort_perm", "ProofSort.mem_sort"))
    for name in ("LocalRule", "OneStep", "SmallSubsets", "WitnessDerives", "ZeroThree"):
        add(name)
    add("PositiveCheck", axioms=("PositiveCheck.derive_of_checked",))
    add("PositiveArithmetic", axioms=("PositiveArithmetic.charge_of_nat", "PositiveArithmetic.chargeRun_sound"))
    add("PositiveFast", axioms=("PositiveFast.derive_of_checked", "PositiveFast.row47", "PositiveFast.row113"))
    add("PositiveOneStep", w406=True, axioms=("PositiveOneStep.children47", "PositiveOneStep.step47", "PositiveOneStep.closes113"))
    add("PositiveListSubsets")
    add("PositiveSelections", axioms=("PositiveSelections.children_cover",))
    add("PositiveGenerated", axioms=("PositiveGenerated.derive_of_checked",))
    add("PositiveListCheck", axioms=("PositiveListCheck.derive_of_checked",))
    add("PositiveBenchmarkData")
    add("PositiveListBenchmark", axioms=("PositiveListBenchmark.actual_rows",))
    request = {"upstream_base": UPSTREAM, "modules": modules, "worker_origin": W114,
               "purpose": "Closed and conditional positive-three one-step derivations; real large-row benchmark"}
    dest = evidence / "research/math-fleet/workers/w114/checker/development-request.json"
    dest.write_text(json.dumps(request, indent=2) + "\n")

if __name__ == "__main__":
    prepare(Path(sys.argv[1]).resolve())
