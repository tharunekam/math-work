"""Replay the W871 core proofs from the exact requested research revision."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SRC = "research/lefttosolve/Erdos39.erdos_39/w871"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
TARGETS = {
    "SparseAnchor": ("Erdos39.SparseAnchor", ["triple_on_window", "far_index"]),
    "SignedDyadicTags": ("Erdos39.SignedDyadicTags", ["tag_injective", "adjacent_tag_sums_ne", "recover"]),
    "ValuationCapacity": ("Erdos39.ValuationCapacity",
                          ["marks_le_capacity", "product_le_binary_width", "no_scale_29_assignment"]),
    "Arc122Arithmetic": ("Erdos39.Arc122Arithmetic",
                         ["quota_spec", "cyclic_rows", "cyclic_order", "square_intervals",
                          "starter_spans", "short_rows", "full_rows", "totals"]),
    "BoundedDyadicCodec": ("Erdos39.BoundedDyadicCodec", ["decode", "scale122"]),
    "BoundedSidonAssembly": ("Erdos39.BoundedSidonAssembly", ["encoded_is_sidon", "encode_injective", "scale123"]),
    "BinaryResidues": ("Erdos39.BinaryResidues",
                       ["count_asTrie", "fits_actual", "product_le_power", "no_actual_scale_29_assignment"]),
    "ShiftedArcGeometry": ("Erdos39.ShiftedArcGeometry",
                           ["rank_from_increment", "slot_injective", "separated_ranks", "forbidden_adjacent"]),
    "StationaryDigit": ("Erdos39.StationaryDigit", ["window", "centered"]),
    "Arc123Arithmetic": ("Erdos39.Arc123Arithmetic",
                         ["quota_spec", "pieces", "four_sites", "every_piece_eligible", "short_windows", "rank_pools", "full_windows", "totals"]),
    "ArcEdgeBudget": ("Erdos39.ShiftedArcGeometry", ["edgeCode_injective"]),
    "TwoLiftGap": ("Erdos39.TwoLiftGap", ["recover_lifted"]),
    "TwoLiftEndpoints": ("Erdos39.TwoLiftGap", ["endpoint_classes_coprime", "endpoint_classes_prime"]),
    "TwoLiftAllocation": ("Erdos39.TwoLiftGap", ["unique_lift", "allocated_pair_unique"]),
    "PrimeOrderKernel": ("Erdos39.PrimeOrderKernel", ["large_order_certificate"]),
    "PrimeOrderFacts": ("Erdos39.PrimeOrderFacts", ["small_prime", "first_power", "second_power", "third_power"]),
    "LiftedPrime": ("Erdos39.LiftedPrime", ["prime", "actual_pair_unique"]),
    "TwoLiftEdgeBudget": ("Erdos39.TwoLiftEdge", ["edgeCode_injective"]),
    "ArcOriginSelection": ("Erdos39.ArcOriginSelection",
                           ["terminal_selection", "terminal_vertex_incidences", "terminal_edge_incidences",
                            "select_exact_quota", "finite_origin_mean"]),
    "TwoLiftSmallWindow": ("Erdos39.TwoLiftSmallWindow", ["adjacent_exact", "window_pair", "scale76to98"]),
    "ArcOriginFrequency": ("Erdos39.ArcOriginSelection", ["exact_origin_frequency", "shifted_vertex_incidences"]),
    "TwoLiftFiniteSelection": ("Erdos39.TwoLiftFiniteSelection", ["select"]),
    "LiftedInventory": ("Erdos39.LiftedInventory", ["drop_spec", "allocate"]),
    "PrefixPrimes": ("Erdos39.PrefixPrimes", ["ordinary67", "ordinary3067", "cyclic34500001"]),
    "PrefixCyclicSimple": ("Erdos39.PrefixCyclicSimple", ["simple_rows", "binding_row"]),
    "SeedFinite": ("Erdos39.SeedFinite", ["row_spec", "exact_quota", "gap_le_29", "gap_unique", "row_sidon", "seed_totals"]),
    "OrdinaryRulerGap": ("Erdos39.OrdinaryRulerGap", ["gap", "unique"]),
    "OrdinaryFamily": ("Erdos39.OrdinaryFamily", ["row_spec", "gap_bounds", "clears_seed", "diameter", "gap_unique"]),
    "CyclicPrimitive": ("Erdos39.CyclicPrimitive", ["full_period", "powers_injective"]),
    "CyclicRuler": ("Erdos39.CyclicRuler", ["point_bounds", "oriented_difference"]),
    "CyclicUnwrap": ("Erdos39.CyclicRuler", ["offset_injective", "offset_gap_unique"]),
    "TerminalChain": ("Erdos39.TerminalChain", ["step_exists", "pair_geometry", "terminal_family"]),
    "TerminalFamily": ("Erdos39.TerminalFamily", ["rank_data", "class_exclusive", "difference_unique", "exists_family"]),
    "Horizon123Encoding": ("Erdos39.Horizon123Encoding", ["parameters", "encode_injective", "coded_band"]),
    "EarlyPrefix": ("Erdos39.EarlyPrefix", ["row_spec", "diameter", "gap_unique", "forbidden_length", "forbidden_spec"]),
    "DyadicRowPlacement": ("Erdos39.DyadicRowPlacement", ["row"]),
    "TerminalRows": ("Erdos39.TerminalRows", ["family", "exists_rows"]),
    "FiniteRowsAssembly": ("Erdos39.FiniteRowsAssembly", ["assemble"]),
    "TerminalSidon": ("Erdos39.TerminalSidon", ["exists_sidon_in_bands"]),
    "StationaryGeometry": ("Erdos39.StationaryGeometry", ["adjacent", "gap_bounds"]),
    "StationaryFamily": ("Erdos39.StationaryFamily", ["rank_count", "origin_bound", "member", "physical_bound", "class_exclusive", "avoids_short", "gap_bounds"]),
    "CircularWindowSelection": ("Erdos39.CircularWindowSelection", ["incidence_count", "winner_spec"]),
    "ShortWindowFamily": ("Erdos39.ShortWindowFamily", ["rank_count", "member", "pool_bounds", "class_exclusive", "gap_bounds", "ranked_placement"]),
    "InitialLiftAccounting": ("Erdos39.InitialLiftAccounting", ["budget", "total"]),
    "CyclicPrefixSelection": ("Erdos39.CyclicPrefixSelection", ["select"]),
    "CyclicPrefixFamily": ("Erdos39.CyclicPrefixFamily", ["exists_state"]),
    "InitialLiftInventory": ("Erdos39.InitialLiftInventory", ["rank_count", "class_exclusive", "pool_spec", "terminal"]),
    "JointLiftRanks": ("Erdos39.JointLiftRanks", ["class_exclusive", "pair_unique"]),
    "JointLiftScales": ("Erdos39.JointLiftScales", ["family"]),
    "LiftedDyadicPlacement": ("Erdos39.LiftedDyadicPlacement", ["from_physical"]),
    "LiftedRows": ("Erdos39.LiftedRows", ["family"]),
    "HorizonRowsAssembly": ("Erdos39.HorizonRowsAssembly", ["assemble", "splice"]),
    "CyclicPoints": ("Erdos39.CyclicPoints", ["row_spec", "gap_unique", "gap_not_forbidden"]),
    "Prefix72": ("Erdos39.Prefix72", ["row_spec", "diameter", "gap_unique"]),
    "FiniteHorizon123": ("Erdos39.FiniteHorizon123", ["exists_sidon_in_all_bands"]),
    "PeakExtension": ("Erdos39.PeakExtension", ["point_bounds", "point_inc", "extend", "sums"]),
    "PeakSequence": ("Erdos39.PeakSequence", ["infinite_peaks"]),
    "UnboundedPrimes": ("Erdos39.UnboundedPrimes", ["exists_prime_above"]),
    "PeakPrefix": ("Erdos39.PeakPrefix", ["ruler_of_sums", "from_finite", "preserve_cutoff"]),
    "PeakHorizon": ("Erdos39.PeakHorizon", ["extend_any", "peaks_with_all_bands"]),
    "SidonGapCount": ("Erdos39.SidonGapCount", ["member", "distinct", "bound"]),
    "PeakDips": ("Erdos39.PeakDips", ["before_prime_block", "paired_cutoffs"]),
    "PeakDipRate": ("Erdos39.PeakDipRate", ["peaks_and_dips"]),
    "UnspentAdjacentGaps": ("Erdos39.UnspentAdjacentGaps", ["mem_missing", "missing_nodup", "small_budget", "extension_bound", "all_in_interval"]),
    "GapWeightBudget": ("Erdos39.GapWeightBudget", ["budget"]),
    "DenseWindowMoments": ("Erdos39.DenseWindowMoments", ["finite_cauchy", "first_moment", "second_moment", "window_pair_bound", "window_pair_bound_interval", "cancel_window_width"]),
    "DensePrefixPowers": ("Erdos39.DensePrefixPowers", ["bound"]),
    "DensePrefixBound": ("Erdos39.DensePrefixBound", ["packing", "unspent_bound", "interval_bound"]),
    "DensePrefixScales": ("Erdos39.DensePrefixScales", ["interval_count", "initial_count", "arbitrarily_sparse", "below_four_ninths"]),
    "SharedWindowBudget": ("Erdos39.SharedWindowBudget", ["pairWeight_append", "two_interval"]),
    "InfiniteGreedy": ("Erdos39.InfiniteGreedy",
                       ["mark_bounds", "mark_increasing", "range_sidon", "infinite_sidon_cubic", "cubic_cutoff"]),
    "SparseAnchorRatio": ("Erdos39.SparseAnchor",
                          ["eventual_relative_step", "schedule_for_budget", "exists_anchors"]),
}


def replay(repo, revision, lean, modules):
    def git(*args):
        return subprocess.check_output(["git", "-C", repo, *args])

    commit = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if PIN not in version or "version 4.33.1," not in version:
        raise ValueError(f"unexpected Lean compiler: {version}")
    receipt = {"scope": "Standalone core theorems for the Erdos 39 research branch.",
               "source_commit": commit, "lean_version": version,
               "environment": {"LEAN_PATH": "."}, "sha256": {}, "runs": []}

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=".")
        def run(*args):
            proc = subprocess.run([lean, *args], cwd=work, env=env, capture_output=True, text=True)
            receipt["runs"].append({"argv": [lean, *args], "exit_code": proc.returncode,
                                    "stdout": proc.stdout, "stderr": proc.stderr})
            if proc.returncode:
                sys.stderr.write(proc.stdout + proc.stderr)
                raise RuntimeError(f"Lean exited with code {proc.returncode}: {args[-1]}")
            return proc.stdout

        declarations = []
        for mod in modules:
            filename = mod + ".lean"
            src = git("show", f"{commit}:{SRC}/{filename}")
            if re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", src):
                raise ValueError(f"forbidden proof declaration or placeholder in {filename}")
            (work / filename).write_bytes(src)
            receipt["sha256"][filename] = hashlib.sha256(src).hexdigest()
            run("-j1", "-DwarningAsError=true", "-o", mod + ".olean", filename)
            namespace, names = TARGETS[mod]
            declarations.extend(namespace + "." + name for name in names)
        audit = ["prelude", *("import " + m for m in modules),
                 *("#print axioms " + decl for decl in declarations)]
        receipt["audit_source"] = "\n".join(audit) + "\n"
        (work / "Audit.lean").write_text(receipt["audit_source"])
        reports = run("-j1", "-DwarningAsError=true", "Audit.lean").splitlines()
        for decl in declarations:
            prefix = f"'{decl}' depends on axioms: "
            if f"'{decl}' does not depend on any axioms" in reports:
                continue
            for line in reports:
                if line.startswith(prefix + "[") and line.endswith("]"):
                    if set(line[len(prefix)+1:-1].split(", ")) <= ALLOWED:
                        break
            else:
                raise ValueError(f"unrecognized axiom report for {decl}")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="a local Git revision with the research sources")
    parser.add_argument("--repo", default=".", help="the math-work checkout")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    parser.add_argument("--modules", nargs="+", choices=TARGETS, default=list(TARGETS),
                        help="in dependency order, including required imports")
    args = parser.parse_args()
    exe = shutil.which(args.lean)
    if exe is None:
        parser.error(f"compiler unavailable: {args.lean}")
    result = replay(args.repo, args.revision, str(Path(exe).absolute()), args.modules)
    print(json.dumps(result, ensure_ascii=False, indent=2))
