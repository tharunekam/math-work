"""Stage W406's kernel-reducible sort in the pinned W114 one-step development."""
import json
import os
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

def repair_branch61_classifier(path):
    """Mark only composite hints verified by the same sound W114 slow checker."""
    script = Path(__file__).resolve().parent / "repair_branch61_tables.mjs"
    subprocess.run(["node", str(script), str(path), str(path)], check=True)

def prepare(evidence):
    actual = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
    if actual != W114:
        raise ValueError(f"expected W114 {W114}, found {actual}")
    dev = evidence / RUN / "development"
    src = Path(__file__).resolve().parent
    reflection = os.environ.get("W406_REFLECTION") == "true"
    if reflection:
        repair_branch61_classifier(dev / "ZeroThree.lean")
    worker_modules = (("ProofSort", "PositiveNat", "PositiveBudget", "PositiveWeights",
                       "PositiveReflection", "PositiveReflectionRows") if reflection
                      else ("ProofSort", "PositiveOneStep"))
    for name in worker_modules:
        shutil.copyfile(src / (name + ".lean"), dev / (name + ".lean"))
    for name in ("PositiveCheck", "PositiveSelections"):
        path = dev / (name + ".lean")
        path.write_text(patch_positive(path.read_text(), name == "PositiveSelections"))
    generated = dev / "PositiveGenerated.lean"
    source = replace_once(generated.read_text(), "      simp [y]", "      simp [y, candidate]")
    source = replace_once(source, "apply PositiveFast.derive_of_checked (cs :=",
                          "apply PositiveFast.derive_of_checked (p := p) (cs :=")
    generated.write_text(source)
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
    if reflection:
        # The reflected adapter uses only W114's generic soundness. Its own literal
        # fixtures exercise 43, 47 and 113 after that bridge has been installed.
        fast = dev / "PositiveFast.lean"
        marker = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 8000000 in\ntheorem row47"
        original = fast.read_text()
        if original.count(marker) != 1:
            raise ValueError("could not isolate W114's terminal literal fixtures")
        fast.write_text(original.partition(marker)[0] + "end MathFleet.W114.PositiveFast\n")
        add("PositiveFast", axioms=("PositiveFast.derive_of_checked",))
        add("PositiveSelections", axioms=("PositiveSelections.children_cover",))
        add("PositiveGenerated", axioms=("PositiveGenerated.derive_of_checked",))
        add("PositiveNat", w406=True)
        add("PositiveBudget", w406=True, axioms=("PositiveBudget.canonical",))
        add("PositiveWeights", w406=True, axioms=("PositiveWeights.complete", "PositiveWeights.bounds"))
        add("PositiveReflection", w406=True, axioms=("PositiveReflection.bounds", "PositiveReflection.derive"))
        from prepare_packed import append_request as append_packed_request
        append_packed_request(evidence, modules)
        add("PositiveReflectionRows", w406=True,
            axioms=tuple("PositiveReflectionRows." + n for n in
                         ("row43", "row47", "row113", "step43", "step47", "closes113")))
        from render_outer import independent, render
        (dev / "IndependentOuter.lean").write_text(independent(evidence))
        add("IndependentOuter", w406=True,
            axioms=tuple("IndependentOuter.closed" + str(b) for b in (71, 103, 113, 127)))
        (dev / "ReflectedOuter.lean").write_text(render(evidence, compact=True))
        zeros = ("closed_40_257_0_35184372088832_61_103_127_151_191_257",
                 "closed_40_383_0_2251799813685248_43_61_103_127_151_191_383",
                 "closed_41_191_0_4398046511104_43_61_103_113_127_191",
                 "closed_44_71_0_268435456_13_19_43_61_71")
        add("Branch61Compact", axioms=tuple("ZeroThree.Branch61Compact." + name for name in zeros))
        add("ReflectedOuter", w406=True, axioms=("ReflectedOuter.finish43",))
    else:
        add("PositiveFast", axioms=("PositiveFast.derive_of_checked", "PositiveFast.row47", "PositiveFast.row113"))
        add("PositiveOneStep", w406=True, axioms=("PositiveOneStep.children47", "PositiveOneStep.step47", "PositiveOneStep.closes113"))
        add("PositiveListSubsets")
        add("PositiveSelections", axioms=("PositiveSelections.children_cover",))
        add("PositiveGenerated", axioms=("PositiveGenerated.derive_of_checked",))
        add("PositiveListCheck", axioms=("PositiveListCheck.derive_of_checked",))
        add("PositiveBenchmarkData")
        benchmark = dev / "PositiveListBenchmark.lean"
        module_namespace = "namespace MathFleet.W114.PositiveListBenchmark"
        benchmark.write_text(replace_once(
            benchmark.read_text(), module_namespace,
            "/-! W114's original positive price and complete-child benchmarks. -/\n" + module_namespace))
        add("PositiveListBenchmark", axioms=("PositiveListBenchmark.actual_rows",))
    request = {"upstream_base": UPSTREAM, "modules": modules, "worker_origin": W114,
               "purpose": "Closed and conditional positive-three one-step derivations; real large-row benchmark"}
    dest = evidence / "research/math-fleet/workers/w114/checker/development-request.json"
    dest.write_text(json.dumps(request, indent=2) + "\n")

if __name__ == "__main__":
    prepare(Path(sys.argv[1]).resolve())
