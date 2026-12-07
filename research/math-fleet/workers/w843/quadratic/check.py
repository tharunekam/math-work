"""Compile the actual source and check every advertised declaration's axioms."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def main():
    source, report = map(Path, sys.argv[1:])
    modules = {
        "TailMatching": ("Fleet687.Tail", ["cover_iff_rainbow", "maximum_coverage", "three_span"]),
        "QuadraticResidual": ("Fleet687.Quadratic", ["residual_iff_eventual", "residual_of_little_o"]),
        "ParityQuotient": ("Fleet687.ParityQuotient", [
            "double_odd_cover", "halve_even_cover", "cover_iff_odd_half", "maximum_eq_twice_add_one",
        ]),
        "PrimeGrowth": ("Fleet687.PrimeGrowth", [
            "extend_by_two", "growth_at_prime", "growth_between", "maximum_is_odd",
        ]),
        "WheelReflection": ("Fleet687.WheelReflection", [
            "coprime_iff_at_opposite", "reflect_gap", "unit_near_half_multiple",
            "long_gap_not_centered", "long_gap_has_distinct_reflection",
        ]),
        "AffineCapacity": ("Fleet687.AffineCapacity", [
            "interval_capacity", "covered_lt_wheel_window", "Y_lt_wheel_window", "Y_lt_wheel_window_of_le",
            "capacity_budget_of_inverse_sum", "Y_lt_reciprocal_wheel",
        ]),
        "AffineCapacityExamples": ("Fleet687.AffineCapacity", [
            "Y_lt_6_through_5",
            "Y_lt_10_through_7",
            "Y_lt_438_through_61",
            "Y_lt_2460_through_137",
            "Y_lt_15450_through_251",
            "Y_lt_139020_through_541",
            "Y_lt_2776620_through_997",
        ]),
        "DyadicWheel": ("Fleet687.DyadicWheel", [
            "dyadic_tail_card", "mass_le_card_div", "shell_mass", "doubling_shell_mass", "mass_four_fifths",
            "Y_below_dyadic_window", "Y_subexponential_all_cutoffs",
        ]),
        "DyadicReal": ("Fleet687.DyadicWheel", ["log_Y_add_one_le", "Y_add_one_le_exp"]),
        "Bonferroni": ("Fleet687.Bonferroni", ["truncation_error", "interval_sandwich", "Y_lt_of_positive_truncation"]),
        "IntersectionCounts": ("Fleet687.Bonferroni", ["moment_eq_intersections","intersection_is_class","class_count_bounds","assignment_intersection_bounds","moment_bounds","Y_lt_of_prime_products"]),
        "EulerBounds": ("Fleet687.Bonferroni", ["two_euler_products","omitted_mass","signed_subset_sum","lower_truncated_density","half_density"]),
        "Quasipolynomial": ("Fleet687.Bonferroni", ["sum_by_card","Y_lt_by_truncated_sieve","term_count","Y_quasipolynomial"]),
        "BlockProduct": ("Fleet687.Bonferroni", ["product_lower_of_factor_bounds"]),
        "BlockSupport": ("Fleet687.Bonferroni", ["recover_prime_subset", "prime_support_card_le", "block_exponent_sum", "block_product_size"]),
        "BlockRounding": ("Fleet687.Bonferroni", ["intersection_discrepancy", "signed_support_rounding", "Y_lt_of_signed_support"]),
        "BlockEnvelope": ("Fleet687.Bonferroni", ["block_trunc_envelopes", "block_trunc_gap"]),
        "BlockConvolution": ("Fleet687.Bonferroni", ["recover_join_factors", "familySum_join", "familySum_indicators"]),
        "BlockExtension": ("Fleet687.Bonferroni", ["mem_joinFamilies_iff", "extend_block_family"]),
        "BlockState": ("Fleet687.Bonferroni", ["sieve_seed_valid","sieve_next_valid","sieve_step_sandwich","sieve_step_relative","sieve_seed_evaluation","sieve_next_evaluation"]),
        "BlockIteration": ("Fleet687.Bonferroni", ["accumulated_valid","accumulated_sandwich","accumulated_relative","accumulated_fraction","accumulated_half"]),
        "BlockModulus": ("Fleet687.Bonferroni", ["accumulated_carrier","accumulated_modulus"]),
        "BlockCanonical": ("Fleet687.Bonferroni", ["Y_lt_of_block_fraction","Y_lt_of_accumulated"]),
        "BlockPolynomial": ("Fleet687.Bonferroni", ["Y_polynomial"]),
        "BlockOrders": ("Fleet687.Bonferroni", ["triple_tilt","smaller_block_budget","general_block_exponents"]),
        "BlockWindow": ("Fleet687.Bonferroni", ["scale_setup","order_moduli"]),
        "BlockImproved": ("Fleet687.Bonferroni", ["short_order_moments", "Y_polynomial_53"]),
        "BlockCapped": ("Fleet687.Bonferroni", ["capped_order_moduli","Y_polynomial_42"]),
        "BlockFactorial": ("Fleet687.Bonferroni", ["factorial_rankMass","odd_block_density","factorial_decay","factorial_relative_budget"]),
        "BlockThirty": ("Fleet687.Bonferroni", ["Y_polynomial_30"]),
        "BlockPartition": ("Fleet687.Bonferroni", ["mem_scaleBlock","prime_block_partition","scaleBlock_disjoint","canonical_block_window"]),
        "BlockMoments": ("Fleet687.Bonferroni", ["block_weight_bounds", "retain_half", "geometric_error_budget"]),
        "BlockShell": ("Fleet687.Bonferroni", ["dyadic_block_estimates"]),
        "PrimeCountBridge": ("Fleet687.PrimeCount", [
            "covered_lt_window", "prime_count_majorant", "eventually_log_square",
            "little_o_of_quadratic", "residual_of_quadratic",
        ]),
        "BlockThreeHalves": ("Fleet687.DyadicWheel", [
            "consecutive_shell_mass",
            "power_two_block_mass",
        ]),
        "BlockSeventh": ("Fleet687.Bonferroni", [
            "fifth_weight_density",
            "scale_block_mass",
            "scale_block_density",
        ]),
        "BlockPaired": ("Fleet687.Bonferroni", [
            "paired_factorial_decay",
            "paired_relative_budget",
            "paired_block_moments",
        ]),
        "BlockNineteen": ("Fleet687.Bonferroni", [
            "paired_exponent_identity",
            "two_capped_order_moduli",
            "canonical_second_block",
            "Y_polynomial_19",
        ]),
        "SquareWheel": ("Fleet687.Bonferroni", [
            "full_density_nonneg",
            "full_density_square",
        ]),
        "BlockFifth": ("Fleet687.Bonferroni", [
            "seventeenth_weight_density",
            "scale_block_fifth",
        ]),
        "BlockShifted": ("Fleet687.Bonferroni", [
            "shifted_relative_budget",
            "shifted_block_moments",
        ]),
        "BlockShiftedRanks": ("Fleet687.Bonferroni", [
            "shifted_exponent_identity",
            "shifted_tail_exponents",
        ]),
        "BlockSingleExtra": ("Fleet687.Bonferroni", [
            "accumulated_one_extra",
        ]),
        "BlockActualDensity": ("Fleet687.Bonferroni", [
            "Y_lt_of_block_density",
        ]),
        "BlockCubeModulus": ("Fleet687.Bonferroni", [
            "shifted_cubed_modulus",
        ]),
        "BlockWindowMargins": ("Fleet687.Bonferroni", [
            "fifteenth_survivor_margin",
        ]),
        "BlockFifteen": ("Fleet687.Bonferroni", [
            "Y_polynomial_15",
        ]),
    }
    module = source.stem
    namespace, theorems = modules[module]
    data = source.read_bytes()
    if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", data):
        raise ValueError(f"invalid declaration in {source.name}")
    obj = report / (module + ".olean")
    args = ["lean", "-j1", "-DwarningAsError=true", "--root=" + str(source.parent), "-o", str(obj), str(source)]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(report.resolve()), env.get("LEAN_PATH", "")])
    result = subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode()
    (report / (module + ".log")).write_text(output)
    print(output, end="")
    receipt = {
        "source": source.name,
        "sha256": sha256(data).hexdigest(),
        "command": args,
        "exit": result.returncode,
        "theorems": {},
    }
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    if result.returncode == 0 and "sorryAx" not in output and "uses 'sorry'" not in output:
        for theorem in theorems:
            name = namespace + "." + theorem
            pattern = "'" + re.escape(name) + r"' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)"
            matches = re.findall(pattern, output)
            if len(matches) != 1:
                raise ValueError("missing axiom report: " + name)
            axioms = {a.strip() for a in matches[0].split(",") if a.strip()}
            if not axioms <= permitted:
                raise ValueError(str(axioms - permitted))
            receipt["theorems"][name] = sorted(axioms)
        receipt["olean_sha256"] = sha256(obj.read_bytes()).hexdigest()
    (report / (module + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
    if result.returncode or len(receipt["theorems"]) != len(theorems):
        raise SystemExit(result.returncode or 1)


if __name__ == "__main__":
    main()
