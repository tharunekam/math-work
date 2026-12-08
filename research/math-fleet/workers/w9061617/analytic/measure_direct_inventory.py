"""Measure the selected W9061617 direct route against the signed checker cap.

Place the original W843 full-sources.zip and object-analysis.zip beside each
other, or pass their paths explicitly. This counts source text, not proof
correctness. The immutable original sources have a separate kernel receipt.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import zipfile

DIRECT = ["ExteriorIntegralBlocks","PhysicalWindowModes","ShiftedStationaryModes","LogStationaryModes","ExteriorFrequencies","ShiftedStationaryIntegral","ShiftedStationaryWeight","LogStationaryIntegral","TiltedPhaseJets","ConjugateLogStationary","StationaryFrequencyBands","StationaryCommonFresnel","DualFifthDerivative","DualFrequencyJet","FourthLogSmall","FourthLogScales","AngularLogJet","HigherDerivativeTest","GeometricShifts","AdjustableDerivativeTest","AveragedCorrelation", "BilateralWindowTail", "DiscreteCurvatureTest","CoarseCanonicalLog", "CoarseLargeLog","CorrelationCurvature","CoarseDerivativeMargins","CoarseStationaryPhase","FiniteACorrelation","FiniteAIteration","FiniteFresnel","FirstDerivativeIntegral","FourierModeEstimate","FrequencyWindowBounds","IntegerWindowModes","LogDerivativeChain","LogWindowPhase","MixedCurvature", "MixedDifferenceMVT","OscillatoryTail","PairedModeTail","SecondDerivativeIntegral","SharpPoissonWindow","ShiftBoxWeights","ShiftPowerAverage","ShiftedDualDerivatives","ShiftedLogDual","StationaryApproximation","StationaryModeBlock","TruncatedPoisson"]
ROOTS = ["É.æ","É.yx","É.Θ","É.Ř","É.Η","É.arq","É.W843DyadicBound","É.𝓼"]
CUT = {"É.w843_dyadic_exists", "É.ᾙ", "É.w843_large_dyadic"}
EXPECTED = ("0e9265de9bd3d4e91ae9e00b7a43b789e40bf489f590f064047bb701025b6633", "4451e8b2f7f08b74f2e269719993cbd297d2a6870fd5b1fde151f9f589432434")


def text_bytes(text):
    return len(text.encode("utf-8"))


def measure(source_zip, object_zip, directory):
    binary = [path.read_bytes() for path in (source_zip, object_zip)]
    hashes = tuple(hashlib.sha256(item).hexdigest() for item in binary)
    if hashes != EXPECTED:
        raise ValueError("W843 archives differ from the immutable native run")
    with zipfile.ZipFile(source_zip) as sources, zipfile.ZipFile(object_zip) as objects:
        from physical_context import alias_context
        dependencies = defaultdict(set)
        for row in json.loads(objects.read("analysis/declarations.json")):
            dependencies[row["name"]].update(row["dependencies"])
        result = {}
        for kind in ("gap", "mass"):
            measured = json.loads(objects.read("analysis/closure-" + kind + ".json"))
            valid = set(measured["kept_names"])
            if not set(ROOTS) <= valid:
                raise ValueError("Unknown original declaration")
            seen, stack, lines = set(), [measured["root"], *ROOTS], defaultdict(set)
            while stack:
                name = stack.pop()
                if name in seen or name in CUT or name not in valid:
                    continue
                seen.add(name)
                stack.extend(dependencies[name])
                span = measured["resolved_spans"].get(name)
                if span:
                    first, _, last, _ = span["span"]
                    lines[span["module"]].update(range(first - 1, last))
            sizes = {}
            for name, indices in sorted(lines.items()):
                buf = sources.read(name.replace(".", "/") + ".lean").splitlines(keepends=True)
                sizes[name] = sum(len(buf[i]) for i in indices)
            result[kind] = {"original_span_union": sum(sizes.values()), "original_modules": sizes,
                            "original_global_renaming_context": alias_context(sources, lines)}
        original = sources.read("DensityTail.lean")
    from mass_projection import DIRECT_ROOT, mass_projection
    from rewrite_weak_dyadic import EDITS, rewrite
    changed = rewrite(original, "original")
    caller_delta = (len(changed) - len(original) + text_bytes(EDITS[0][0])
                    - text_bytes("import WeakDyadicReuse\n") + text_bytes("import CriticalLine\n"))
    files = {name: (directory / (name + ".lean")).read_bytes() for name in [*DIRECT, "WeakDyadicReuse"]}
    from compact_direct_helpers import fragments
    before, after, source_order = fragments(files)
    old_window, new_window = mass_projection(original)
    for kind, entry in result.items():
        window_delta = 0
        if kind == "mass":
            window_delta = (text_bytes(new_window) - text_bytes(old_window) + text_bytes(DIRECT_ROOT)
                            - entry["original_modules"]["ClassicalGap"])
        entry["mass_projection_byte_delta"] = window_delta
        size = entry["original_span_union"] + sum(map(len, files.values())) + caller_delta + window_delta
        joined = size - sum(map(len, files.values())) + len(before) + len(after)
        entry.update(raw_source_inventory=size, remaining_before_context_or_missing_material=524288-size,
                     joined_source_inventory=joined, joined_remaining_before_context_or_missing_material=524288-joined,
                     joined_plus_global_renamings=joined+entry["original_global_renaming_context"]["bytes"])
    return {"ordered_new_sources_before_the_dyadic_estimate": source_order,
            "new_fragment_bytes": [len(before), len(after)],
            "new_fragment_sha256": [hashlib.sha256(data).hexdigest() for data in (before, after)],
            "archives_sha256": hashes, "old_rewritten_caller_byte_delta": caller_delta,
            "source_bytes": {k: len(v) for k, v in files.items()},
            "source_sha256": {k: hashlib.sha256(v).hexdigest() for k, v in files.items()},
            "closure": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("objects", type=Path)
    args = parser.parse_args()
    print(json.dumps(measure(args.sources, args.objects, Path(__file__).resolve().parent), indent=2))
