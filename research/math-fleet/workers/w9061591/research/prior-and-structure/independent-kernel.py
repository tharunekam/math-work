#!/usr/bin/env python3
"""Compile independent W91 research modules on the pinned Lean and Mathlib."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

source, statement, formal, receipt = map(lambda p: Path(p).resolve(), sys.argv[1:5])
receipt.mkdir(exist_ok=True, parents=True)
build = receipt.parent / "lean-replay"
build.mkdir(exist_ok=True)
module_dir = build / "OMAStatements"
module_dir.mkdir(exist_ok=True)
name = "S_wpc_yang_mills_existence_and_mass_gap"
canonical = statement.read_bytes()
blob = hashlib.sha1(b"blob " + str(len(canonical)).encode() + b"\0" + canonical).hexdigest()
assert blob == "e09f8f87ac691242657e428415b95ca93cdd358d", blob
text = canonical.decode()
start = text.index("\ntheorem main :")
end = text.index("\nend OMA.S_wpc_yang_mills_existence_and_mass_gap", start)
assert text[start:end].count("  sorry") == 1
# Only definitions are imported. The open prize theorem cannot serve as a premise.
(module_dir / (name + ".lean")).write_text(text[:start] + "\n" + text[end:])
inputs = {p.stem: p for p in source.glob("*.lean")}
for p in inputs.values():
    shutil.copyfile(p, build / p.name)
base_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
parts = [str((formal / p).resolve()) for p in base_path.split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *parts]))
roots = [
    "WilsonLatticeReflection", "WilsonReflectionLaw",
    "WilsonExponentialGram", "WilsonPositiveType", "WilsonBoundaryPositive", "WilsonBoundaryIntegral",
    "WilsonL1Extension", "WilsonUnitDensity", "WilsonUnitPairKernel",
    "WilsonComplexCharacter", "WilsonWord", "WilsonPathAlgebra", "WilsonLoopTransport", "WilsonEquivariantLaw",
    "WilsonRectangleTranslation", "WilsonRectangleMarginal", "WilsonPairHaarLaw", "WilsonTwoPlaquetteMarginal",
    "WilsonSeparatedIndependence", "WilsonZeroCouplingTrace", "WilsonMarginalVariation", "WilsonPairVariation",
    "WilsonAllPairLimits", "WilsonPairFunctionals", "WilsonTraceShortDistance", "WilsonTokenCardinality", "WilsonPermutation", "WilsonKernelRiesz", "WilsonQuadratureGrid",
    "WilsonBareTraceMoments", "WilsonQuadratureExact", "WilsonTestQuadrature",
    "WilsonBareTraceConvergence", "WilsonKernelGaussian", "WilsonSusceptibility",
    "WilsonSmoothLimitBound", "WilsonSeparatedKernel", "WilsonTokenObstruction",
    "WilsonPhaseObstruction", "WilsonScalarRelabel", "WilsonBoundedPhaseGrowth", "WilsonJointPlaquette",
    "WilsonMeanActionRate", "WilsonGrowingPatch", "WilsonPatchWeakLimit", "WilsonPatchLogRate",
    "WilsonConstantMomentLimit", "WilsonNonlinearTrace", "WilsonFrobeniusIsometry",
    "WilsonOrderedProduct", "WilsonSurfaceWord", "WilsonStripBoundary", "WilsonRectangleBoundary", "WilsonRectangleRate", "WilsonLoopGauge", "WilsonLoopCharacter"
]
audits = {
    "WilsonReflectionLaw": ["W9061591.WilsonReflection.haar_reflection_law"],
    "WilsonLatticeReflection": ["W9061591.WilsonReflection.temporal_plaquette", "W9061591.WilsonReflection.reflection_energy"],
    "WilsonL1Extension": ["W9061591.WilsonKernel.global_weighted_representer"],
    "WilsonUnitDensity": ["W9061591.WilsonKernel.represent_by_unit_density"],
    "WilsonUnitPairKernel": ["W9061591.WilsonUV.unit_separated_pair_kernel"],
    "WilsonExponentialGram": ["W9061591.PositiveKernel.exponential_gram"],
    "WilsonPositiveType": ["W9061591.WilsonReflection.weight_positive"],
    "WilsonBoundaryPositive": ["W9061591.WilsonReflection.weighted_boundary_form"],
    "WilsonBoundaryIntegral": ["W9061591.WilsonReflection.integral_boundary_nonnegative"],
    "WilsonTokenCardinality": ["W9061591.WilsonReconstruction.complex_token_embedding"],
    "WilsonPermutation": ["W9061591.WilsonPermutation.any_limit_pairing_permute"],
    "WilsonTokenObstruction": ["W9061591.WilsonReconstruction.bare_trace_excludes_reconstruction"],
    "WilsonPhaseObstruction": ["W9061591.WilsonShortDistance.phase_nontrivial"],
    "WilsonScalarRelabel": ["W9061591.WilsonRescaling.converges"],
    "WilsonBoundedPhaseGrowth": ["W9061591.WilsonShortDistance.bounded_moments_force_phase_growth",
        "W9061591.WilsonShortDistance.singleton_requires_unbounded_moments",
        "W9061591.WilsonUV.complex_weighted_bare_convergence"],
    "WilsonConstantMomentLimit": ["W9061591.WilsonUV.constant_limit_from_moments"],
    "WilsonNonlinearTrace": ["W9061591.WilsonUV.nonlinear_converges"],
    "WilsonOrderedProduct": ["W9061591.WilsonOrdered.action_word"],
    "WilsonSurfaceWord": ["W9061591.WilsonOrdered.mean_surface_action"],
    "WilsonRectangleTranslation": ["W9061591.WilsonOrdered.rectangle_translate"],
    "WilsonEquivariantLaw": ["W9061591.WilsonLocalEnergy.equivariant_marginal_bounds"],
    "WilsonRectangleMarginal": ["W9061591.WilsonOrdered.rectangle_marginal_bounds"],
    "WilsonAllPairLimits": ["W9061591.WilsonUV.all_separated_pair_limits"],
    "WilsonPairFunctionals": ["W9061591.WilsonQuadrature.limiting_functional", "W9061591.WilsonUV.all_L1_pair_functionals"],
    "WilsonPairHaarLaw": ["W9061591.WilsonLocalEnergy.pair_marginal_bounds"],
    "WilsonTwoPlaquetteMarginal": ["W9061591.WilsonLocalEnergy.separated_plaquette_pair_bounds", "W9061591.WilsonLocalEnergy.separated_plaquette_pair_zero"],
    "WilsonZeroCouplingTrace": ["W9061591.WilsonLocalEnergy.positive_variances_zero_covariance"],
    "WilsonSeparatedIndependence": ["W9061591.WilsonLocalEnergy.separated_plaquettes_independent", "W9061591.WilsonLocalEnergy.separated_plaquette_covariance_zero"],
    "WilsonMarginalVariation": ["W9061591.WilsonVariation.four_bounds", "W9061591.WilsonVariation.test_comparison_events"],
    "WilsonPairVariation": ["W9061591.WilsonLocalEnergy.separated_plaquette_event_bound", "W9061591.WilsonLocalEnergy.vanishing_coupling_pair_events"],
    "WilsonComplexCharacter": ["W9061591.WilsonCharacter.normalized_bound", "W9061591.WilsonCharacter.normalized_control"],
    "WilsonLoopCharacter": ["W9061591.WilsonOrdered.rectangle_character_moment", "W9061591.WilsonOrdered.rectangle_character_vanishes"],
    "WilsonPathAlgebra": ["W9061591.WilsonOrdered.strip_stokes", "W9061591.WilsonOrdered.stack_stokes", "W9061591.WilsonOrdered.rectangle_stack"],
    "WilsonLoopTransport": ["W9061591.WilsonOrdered.forward_transform", "W9061591.WilsonOrdered.rectangle_transform"],
    "WilsonLoopGauge": ["W9061591.WilsonOrdered.rectangle_action_invariant"],
    "WilsonRectangleRate": ["W9061591.WilsonOrdered.running_fixed_rectangle", "W9061591.WilsonOrdered.growing_rectangle_log_budget"],
    "WilsonRectangleBoundary": ["W9061591.WilsonOrdered.rectangle_action_mean",
        "W9061591.WilsonOrdered.rectangle_frobenius_moment", "W9061591.WilsonOrdered.rectangle_mean_square_vanishes"],
    "WilsonStripBoundary": ["W9061591.WilsonOrdered.strip_boundary_action"],
    "WilsonMeanActionRate": ["W9061591.WilsonQuantization.mean_action_rate"],
    "WilsonGrowingPatch": ["W9061591.WilsonFreeEnergy.growing_patch_flatness"],
    "WilsonPatchWeakLimit": ["W9061591.WilsonFreeEnergy.patch_law_weak_limit",
        "W9061591.WilsonFreeEnergy.continuous_patch_expectation"],
    "WilsonPatchLogRate": ["W9061591.WilsonFreeEnergy.growing_patch_log_budget"],
    "WilsonJointPlaquette": ["W9061591.WilsonFreeEnergy.continuous_patch_concentrates"],
    "WilsonSmoothLimitBound": ["W9061591.WilsonKernel.smooth_Wilson_limit_bound"],
    "WilsonSeparatedKernel": ["W9061591.WilsonUV.separated_pair_kernel"],
    "WilsonTraceShortDistance": ["W9061591.WilsonShortDistance.trace_norm_diverges"],
    "WilsonKernelRiesz": ["W9061591.WilsonKernel.riesz_on_test_image"],
    "WilsonQuadratureGrid": ["W9061591.WilsonQuadrature.torus_sum_le"],
    "WilsonBareTraceMoments": ["W9061591.WilsonUV.finite_normalized_trace_bound"],
    "WilsonQuadratureL1": ["W9061591.WilsonQuadrature.mesh_limit_L1_bound", "W9061591.WilsonQuadrature.iterated_L1_bound"],
    "WilsonBareActionSmear": ["W9061591.WilsonUV.bare_action_smear_vanishes"],
    "WilsonQuadratureExact": ["W9061591.WilsonQuadrature.real_quadrature"],
    "WilsonTestQuadrature": ["W9061591.WilsonQuadrature.suitable_quadrature"],
    "WilsonBareTraceConvergence": ["W9061591.WilsonUV.bareTraceConverges","W9061591.WilsonUV.exists_bare_convergent"],
    "WilsonKernelGaussian": ["W9061591.WilsonKernel.represent_by_density"],
    "WilsonSusceptibility": ["W9061591.WilsonSusceptibility.fixed_volume_vanishes"]
}
status = {}
records = {}
def run(relpath, audit=False):
    stem = str(relpath.with_suffix("")).replace("/", ".")
    log = receipt / (stem + ".log")
    command = ["lean", "-j1"]
    if not audit:
        command.extend(["-o", str(relpath.with_suffix(".olean"))])
    command.append(str(relpath))
    started = time.monotonic()
    with log.open("w") as f:
        f.write("$ " + " ".join(command) + "\n")
        f.flush()
        result = subprocess.run(command, cwd=build, env=env, stdout=f, stderr=subprocess.STDOUT)
    rec = {"source":str(relpath), "source_sha256":hashlib.sha256((build/relpath).read_bytes()).hexdigest(),
           "command":command,"exit":result.returncode,"duration_s":round(time.monotonic()-started,3)}
    warnings = [line for line in log.read_text().splitlines() if ": warning:" in line]
    rec["warnings"] = warnings
    if warnings:
        print("\n".join(warnings), flush=True)
    records[stem] = rec
    print(stem, rec["exit"], rec["duration_s"], flush=True)
    if result.returncode:
        print(log.read_text()[-3800:], flush=True)
    (receipt/"modules.json").write_text(json.dumps(records, indent=2) + "\n")
    return result.returncode == 0
assert run(Path("OMAStatements")/(name+".lean")), "canonical definitions did not compile"
def execute(stem):
    if stem in status:
        return status[stem]
    imports = re.findall(r"^import\s+([^\n]+)", inputs[stem].read_text(), re.M)
    deps = [d for line in imports for d in line.split() if d in inputs]
    if not all([execute(d) for d in deps]):
        status[stem] = False
        records[stem] = {"state":"blocked_by_dependency", "dependencies":deps}
        return False
    status[stem] = run(Path(stem+".lean"))
    if status[stem] and stem in audits:
        auditor = Path("Audit"+stem+".lean")
        (build/auditor).write_text("import "+stem+"\n"+"\n".join("#print axioms "+t for t in audits[stem])+"\n")
        status[stem] = run(auditor, audit=True)
        if status[stem]:
            audit_text = (receipt/("Audit"+stem+".log")).read_text()
            print(audit_text.strip(), flush=True)
            declarations = re.findall(r"depends on axioms:\s*\[(.*?)\]", audit_text, re.S)
            assert len(declarations) + audit_text.count("does not depend on any axioms") == len(audits[stem]), audit_text
            for decl in declarations:
                assert set(a.strip() for a in decl.split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, decl
    return status[stem]
fixture = source / "check-rectangle.mjs"
fixture_result = json.loads(subprocess.check_output(["node", str(fixture)], text=True))
expected = {"groupOrder":24, "fields":332608, "rectangles":1663040,
            "nontrivial":914063, "noncentral":775757, "wrongOrderDetected":554017}
assert fixture_result == expected, fixture_result
single_link = json.loads(subprocess.check_output(["node", str(fixture), "--single-link"], text=True))
assert single_link == {"groupOrder":24,"fields":288,"translatedRectangles":129024,
    "wrappedCounterexamples":[{"l":2,"w":3,"h":1,"expected":2,"actual":1},
                              {"l":2,"w":1,"h":2,"expected":2,"actual":0}]}, single_link
print("Binary tetrahedral rectangle check:", fixture_result, single_link, flush=True)
(receipt / "rectangle-check.json").write_text(json.dumps({
    "command":["node",fixture.name], "source_sha256":hashlib.sha256(fixture.read_bytes()).hexdigest(),
    "result":fixture_result, "single_link":single_link}, indent=2) + "\n")
for root in roots:
    execute(root)
(receipt/"modules.json").write_text(json.dumps(records, indent=2) + "\n")
root_results = {k: status[k] for k in roots}
(receipt/"summary.json").write_text(json.dumps(root_results, indent=2)+"\n")
print("W91_ROOT_OUTCOMES " + json.dumps(root_results, separators=(",",":")), flush=True)
blocked = {k: r["dependencies"] for k,r in records.items() if r.get("state") == "blocked_by_dependency"}
print("W91_BLOCKED_DEPENDENCIES " + json.dumps(blocked, separators=(",",":")), flush=True)
sys.exit(int(not all(status[r] for r in roots)))
