"""Run the conditional checker and then replay its four concrete inputs in isolated Lean namespaces."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import zipfile

here = Path(__file__).resolve().parent
context = runpy.run_path(str(here.parent / "verification/check_mass_bridge.py"))
formal, result, lake, run = (context[k] for k in ("formal", "result", "lake", "run"))
report = context["report"]
report["phase"] = "four-source unconditional composition"
report.pop("exit_code", None)
staging = runpy.run_path(str(here / "compose_clean_fork.py"))
output = formal / "W843Replay"
try:
    staging["stage"](context["upstream"], context["source"], output)
    report["relocated_sources"] = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(output.glob("*.lean"))}
    report["input_blobs"] = list(staging["BLOBS"])
    with (formal / "lakefile.toml").open("a", encoding="utf-8") as config:
        config.write('\n[[lean_lib]]\nname = "W843Replay"\nglobs = ["W843Replay.+"]\n')
        config.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    candidate_errors = {}

    def check_registered_mass():
        for i in (1, 2, 3, 4):
            run([lake, "build", f"W843Replay.Component{i}"], formal, f"original-component-{i}")
        run([lake, "build", "W843Replay.MassBridge"], formal, "bridge-module")
        out = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", output / "RegisteredMass.lean"],
                  formal, "unconditional-registered-mass")
        print(out, flush=True)
        match = re.search(r"W843Replay.registered_mass' depends on axioms:\s*\[([^\]]*)\]", out)
        assert match, out
        report["unconditional_axioms"] = sorted(x.strip() for x in match[1].split(","))
        assert set(report["unconditional_axioms"]) <= context["kernel"]["ALLOWED"]
        report["unconditional_type"] = staging["MASS"]
        report["unconditional_exit"] = 0
        gap = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", output / "RegisteredGap.lean"],
                  formal, "unconditional-registered-gap")
        print(gap, flush=True)
        gap_audit = re.search(r"W843Replay.registered_gap' depends on axioms:\s*\[([^\]]*)\]", gap)
        assert gap_audit, gap
        gap_axioms = sorted(x.strip() for x in gap_audit[1].split(","))
        assert set(gap_axioms) <= context["kernel"]["ALLOWED"]
        report["unconditional_gap"] = {"type": staging["GAP"], "axioms": gap_axioms, "exit": 0}

        try:
            projection = runpy.run_path(str(here / "mass_projection.py"))
            native_archive = Path("original-objects/research/math-fleet/workers/w843/verification"
                                  "/analytic-complete-47722743205/reconstruction/full-sources.zip")
            with zipfile.ZipFile(native_archive) as original:
                density = original.read("DensityTail.lean")
            original_h4 = (context["upstream"] / "proofs" /
                           "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H4.lean").read_bytes()
            mass_source = projection["signed_replay"](density, original_h4)
            trial = output / "MassOnlyWindow.lean"
            trial.write_bytes(mass_source)
            out = run([lake, "env", "lean", "-j1", "-DautoImplicit=true",
                       "-DrelaxedAutoImplicit=true", trial], formal, "mass-only-window")
            match = re.search(r"w843_mass_window' depends on axioms:\s*\[([^\]]*)\]", out)
            assert match, out
            axioms = sorted(x.strip() for x in match[1].split(","))
            assert set(axioms) <= context["kernel"]["ALLOWED"]
            report["mass_only_window"] = {"source_sha256": hashlib.sha256(mass_source).hexdigest(),
                                          "axioms": axioms, "exit_code": 0}
        except (subprocess.CalledProcessError, AssertionError) as error:
            candidate_errors["MassOnlyWindow"] = str(error)

    candidates = [
        ("WeakDyadicReuse", 3, "CriticalLine", "Fleet687.ClassicalPairs.weak_dyadic_eventually"),
        ("FirstDerivativeIntegral", 0, ("CoarseStationaryPhase", "OscillatoryTail"), "Fleet687.ClassicalPairs.first_derivative_integral"),
        ("LogDerivativeChain", 0, ("ShiftedLogDual",), "Fleet687.ClassicalPairs.shifted_curvature_range"),
        ("DualFrequencyJet", 0, ("ShiftedDualDerivatives",), "Fleet687.ClassicalPairs.dualJet_derivative"),
        ("FirstAEstimate", 4, ("FirstADifference", "FiniteACorrelation"), "Fleet687.ClassicalPairs.log_dyadic_one_sixth"),
        ("PhysicalWindowModes", 0, ("FiniteFresnel", "LogWindowPhase", "ShiftedLogDual"), "Fleet687.ClassicalPairs.physical_shifted_mode"),
        ("ShiftedStationaryModes", 4, ("StationaryModeBlock", "ShiftedStationaryIntegral", "StationaryFrequencyBands", "DualFifthDerivative"), "Fleet687.ClassicalPairs.shifted_stationary_modes"),
        ("LogStationaryModes", 3, ("StationaryModeBlock", "LogStationaryIntegral", "StationaryFrequencyBands", "ConjugateLogStationary"), "Fleet687.ClassicalPairs.log_stationary_modes"),
        ("CoarseLargeLog", 0, ("DiscreteCurvatureTest", "LogWindowPhase"), "Fleet687.ClassicalPairs.coarse_large_log"),
        ("CoarseCanonicalLog", 3, ("CanonicalPhases", "CoarseLargeLog"), "Fleet687.ClassicalPairs.coarse_large_log_in_original_phase"),
        ("ExteriorIntegralBlocks", 0, ("FirstDerivativeIntegral", "ExteriorFrequencies"), "Fleet687.ClassicalPairs.negative_exterior_block"),
        ("ExteriorFrequencies", 0, ("StationaryFrequencyBands",), "Fleet687.ClassicalPairs.stationary_edge_frequencies"),
        ("ShiftedStationaryIntegral", 0, ("ShiftedStationaryWeight", "StationaryCommonFresnel", "TiltedPhaseJets"), "Fleet687.ClassicalPairs.normalized_shifted_stationary"),
        ("ShiftedStationaryWeight", 0, ("LogDerivativeChain", "ShiftedDualDerivatives"), "Fleet687.ClassicalPairs.shifted_stationary_curvature"),
        ("LogStationaryIntegral", 0, ("LogDerivativeChain", "StationaryCommonFresnel", "TiltedPhaseJets"), "Fleet687.ClassicalPairs.normalized_log_stationary"),
        ("TiltedPhaseJets", 0, "Mathlib", "Fleet687.ClassicalPairs.jet_iterated"),
        ("ConjugateLogStationary", 0, ("FiniteFresnel", "LogWindowPhase"), "Fleet687.ClassicalPairs.conjugate_log_prefix_norm"),
        ("StationaryFrequencyBands", 0, ("FrequencyWindowBounds",), "Fleet687.ClassicalPairs.interior_stationary"),
        ("StationaryCommonFresnel", 0, ("StationaryApproximation",), "Fleet687.ClassicalPairs.stationary_common_fresnel"),
        ("DualFifthDerivative", 4, ("DualFrequencyJet", "HigherDerivativeTest"), "Fleet687.ClassicalPairs.dual_fifth_derivative"),
        ("FourthLogSmall", 4, ("AngularLogJet", "CoarseCanonicalLog", "FourthLogScales", "HigherDerivativeTest"), "Fleet687.ClassicalPairs.fourth_log_small"),
        ("FourthLogScales", 0, ("CoarseDerivativeMargins",), "Fleet687.ClassicalPairs.fourth_log_scales"),
        ("AngularLogJet", 0, ("LogDerivativeChain", "LogWindowPhase"), "Fleet687.ClassicalPairs.angularLog_fourth_bounds"),
        ("HigherDerivativeTest", 4, ("AdjustableDerivativeTest", "GeometricShifts"), "Fleet687.ClassicalPairs.higher_derivative_test"),
        ("GeometricShifts", 0, "Mathlib", "Fleet687.ClassicalPairs.choose_geometric_shifts"),
        ("AdjustableDerivativeTest", 4, ("CorrelationCurvature", "ShiftBoxWeights"), "Fleet687.ClassicalPairs.adjustable_derivative_test"),
        ("CorrelationCurvature", 4, ("FiniteAIteration", "MixedCurvature"), "Fleet687.ClassicalPairs.correlationRatio_curvature"),
        ("ShiftBoxWeights", 4, ("FiniteAIteration", "ShiftPowerAverage"), "Fleet687.ClassicalPairs.average_terminal_halves"),
        ("FiniteAIteration", 4, ("AveragedCorrelation", "FiniteACorrelation"), "Fleet687.ClassicalPairs.iterate_finite_A"),
        ("MixedCurvature", 0, ("MixedDifferenceMVT", "DiscreteCurvatureTest"), "Fleet687.ClassicalPairs.mixed_correlation_curvature"),
        ("AveragedCorrelation", 0, "Mathlib", "Fleet687.ClassicalPairs.average_correlation_step"),
        ("DiscreteCurvatureTest", 0, ("TruncatedPoisson", "IntegerWindowModes", "SecondDerivativeIntegral"), "Fleet687.ClassicalPairs.discrete_curvature_test"),
        ("CanonicalLargeLog", 3, ("CanonicalPhases", "LargeLogDyadic"), "Fleet687.ClassicalPairs.large_log_in_original_phase"),
        ("LargeLogDyadic", 0, ("DiscreteCurvatureTest", "LargeLogModes", "IntegerWindowModes"), "Fleet687.ClassicalPairs.large_log_poisson"),
        ("LargeLogModes", 0, ("LogWindowPhase", "SecondDerivativeIntegral"), "Fleet687.ClassicalPairs.large_log_mode_bounds"),
        ("LogWindowPhase", 0, ("SharpPoissonWindow", "CoarseStationaryPhase"), "Fleet687.ClassicalPairs.mode_integral_log"),
        ("IntegerWindowModes", 0, "Mathlib", "Fleet687.ClassicalPairs.seventeen_modes"),
        ("FrequencyWindowBounds", 0, ("ShiftPowerAverage",), "Fleet687.ClassicalPairs.endpoint_error_total"),
        ("StationaryModeBlock", 3, ("CriticalLine", "ShiftedDualDerivatives"), "Fleet687.ClassicalPairs.stationary_mode_block"),
        ("TruncatedPoisson", 0, ("FourierModeEstimate", "BilateralWindowTail"), "Fleet687.ClassicalPairs.truncated_poisson_window"),
        ("BilateralWindowTail", 0, "Mathlib", "Fleet687.ClassicalPairs.even_series_truncation"),
        ("FourierModeEstimate", 0, ("SharpPoissonWindow", "PairedModeTail"), "Fleet687.ClassicalPairs.far_window_mode"),
        ("PairedModeTail", 0, ("OscillatoryTail",), "Fleet687.ClassicalPairs.paired_mode_bound"),
        ("SharpPoissonWindow", 0, "Mathlib", "Fleet687.ClassicalPairs.symmetric_poisson_window"),
        ("DirectTrivialPair", 3, "Expdb.ExponentialSums.ExponentPairs", "Expdb.direct_zero_one_pair"),
        ("SecondDerivativeIntegral", 0, ("FirstDerivativeIntegral",), "Fleet687.ClassicalPairs.second_derivative_integral"),
        ("ShiftPowerAverage", 0, "Mathlib", "Fleet687.ClassicalPairs.sum_shift_power"),
        ("CoarseDerivativeMargins", 0, "Mathlib", "Fleet687.ClassicalPairs.fifth_derivative_error"),
        ("StationaryApproximation", 0, ("FirstDerivativeIntegral", "FiniteFresnel"), "Fleet687.ClassicalPairs.stationary_interval_approx"),
        ("MixedDifferenceMVT", 0, "Mathlib", "Fleet687.ClassicalPairs.forwardDiff_magnitude"),
        ("OscillatoryTail", 0, "Mathlib", "Fleet687.ClassicalPairs.oscillatory_tail"),
        ("FiniteACorrelation", 4, "CanonicalPhases", "Fleet687.ClassicalPairs.finite_A_weighted"),
        ("FirstADifference", 4, "CanonicalPhases", "Fleet687.ClassicalPairs.log_correlation_bound"),
        ("InitialBCurvature", 3, "CanonicalPhases", "Fleet687.ClassicalPairs.sqrt_height_of_second_difference"),
    ]
    report["candidate_lemmas"] = {}
    for name, component, original_module, theorem in candidates:
        candidate = (here / (name + ".lean")).read_text(encoding="utf-8")
        imported = {}
        permitted = {0: {"Mathlib"}, 3: {"CanonicalPhases", "CriticalLine", "Expdb.ExponentialSums.ExponentPairs"},
                     4: {"CanonicalPhases", "CriticalLine"}}
        def name_space(index):
            ns = f"W843Replay.Source{index}"
            return ns + ".Fleet687.ZeroFreeRegion" if index == 4 else ns

        staged = {}
        def stage_module(module, ancestry=()):
            if module in ancestry:
                raise ValueError("Local Lean import cycle: " + " -> ".join((*ancestry, module)))
            if module in staged:
                return staged[module]
            source_bytes = (here / (module + ".lean")).read_bytes()
            header, lines = [], source_bytes.decode().splitlines(keepends=True)
            while lines and lines[0].startswith("import "):
                header.append(lines.pop(0).removeprefix("import ").strip())
            if module == name:
                expected = original_module if isinstance(original_module, tuple) else (original_module,)
                assert tuple(header) == expected, (module, header, expected)
            local_imports, original, shared = [], False, False
            for dep in header:
                if (here / (dep + ".lean")).is_file():
                    _, index, has_shared = stage_module(dep, (*ancestry, module))
                    original |= index != 0
                    shared |= index == 0 or has_shared
                    local_imports.append(f"import W843Replay.C{index}.{dep}")
                elif dep != "Mathlib":
                    if dep not in permitted[component]:
                        raise ValueError(f"Unexpected external Lean import {dep} in {module}")
                    original = True
            index = component if original else 0
            directory = output / f"C{index}"
            directory.mkdir(exist_ok=True)
            destination = directory / (module + ".lean")
            imports = [f"import W843Replay.Component{index}" if original else "import Mathlib", *local_imports]
            imported[module] = hashlib.sha256(source_bytes).hexdigest()
            preamble = "\n".join([*imports, "set_option autoImplicit false", "set_option relaxedAutoImplicit false"]) + "\n"
            body = "".join(lines)
            if original:
                opened = "open _root_.Fleet687.ClassicalPairs\n" if shared else ""
                body = f"namespace {name_space(index)}\n" + opened + body + f"\nend {name_space(index)}\n"
            data = (preamble + body).encode()
            if not destination.exists() or destination.read_bytes() != data:
                destination.write_bytes(data)
            staged[module] = destination, index, shared
            return staged[module]

        trial, actual, _ = stage_module(name)
        full_name = f"{name_space(actual)}.{theorem}" if actual else theorem
        module_name = f"W843Replay.C{actual}.{name}"
        entry = {"sha256": hashlib.sha256(candidate.encode()).hexdigest(), "theorem": theorem,
                 "local_module_sha256": imported,
                 "compiled_source_sha256": hashlib.sha256(trial.read_bytes()).hexdigest()}
        report["candidate_lemmas"][name] = entry
        try:
            run([lake, "build", module_name], formal, name + "-module")
            audit = output / f"Audit{name}.lean"
            audit.write_bytes(f"import {module_name}\n#print axioms {full_name}\n".encode())
            out = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", audit], formal, name)
            print(out, flush=True)
            match = re.search(re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", out)
            assert match, out
            entry["axioms"] = sorted(x.strip() for x in match[1].split(","))
            assert set(entry["axioms"]) <= context["kernel"]["ALLOWED"]
            entry["exit_code"] = 0
            if name == "WeakDyadicReuse":
                (output / "WeakDyadicReuse.lean").write_bytes((f"import {module_name}\n").encode())
                run([lake, "build", "W843Replay.WeakDyadicReuse"], formal, "weak-dyadic-module")
                rewrite = runpy.run_path(str(here / "rewrite_weak_dyadic.py"))["rewrite"]
                raw = (context["upstream"] / "proofs" /
                       "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H4.lean").read_bytes()
                reused = output / "ReusableZeroFree.lean"
                reused.write_bytes(rewrite(raw, "signed"))
                run([lake, "build", "W843Replay.Component2"], formal, "zero-free-B-component")
                checked = run([lake, "env", "lean", "-j1", "-DautoImplicit=true",
                               "-DrelaxedAutoImplicit=true", reused], formal, "reused-unconditional-zero-free")
                print(checked, flush=True)
                theorem = "W843Replay.Reused.Fleet687.ZeroFreeRegion.Ì.ao5"
                receipt = re.search(re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", checked)
                assert receipt, checked
                axioms = sorted(x.strip() for x in receipt[1].split(","))
                assert set(axioms) <= context["kernel"]["ALLOWED"]
                report["reused_zero_free"] = {"theorem": theorem, "axioms": axioms, "exit_code": 0,
                                              "source_sha256": hashlib.sha256(reused.read_bytes()).hexdigest()}
        except (subprocess.CalledProcessError, AssertionError) as error:
            candidate_errors[name] = str(error)
            entry["failure"] = str(error)
        if name == "WeakDyadicReuse":
            (result / "dyadic-reuse-receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
            check_registered_mass()
    if candidate_errors:
        raise RuntimeError("Auxiliary candidate diagnostics: " + json.dumps(candidate_errors))
finally:
    (result / "composed-receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("COMPOSED_MASS_RECEIPT", json.dumps(report, ensure_ascii=True), flush=True)
