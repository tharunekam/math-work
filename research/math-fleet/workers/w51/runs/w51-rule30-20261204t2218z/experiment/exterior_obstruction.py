"""Periodic boundary tests for the singleton Rule 30 row. Uses Python 3.10+."""

from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json


def singleton_rows(last_age):
    """Row bit i at age t is the cell at coordinate i-t."""
    rows = [1]
    for _ in range(last_age):
        row = rows[-1]
        rows.append((row << 2) ^ ((row << 1) | row))
    return rows


def forced_columns(east, word, horizon):
    """Column -k at time zero, one bit per depth. Time increases up each integer."""
    center = neighbor = 0
    for t in range(horizon + 1):
        bit = word[t % len(word)]
        center |= bit << t
        neighbor |= (east & 1) << t
        east = ((east << 1) | bit) ^ (east | (east >> 1))
    recovered = [center & 1]
    for depth in range(1, horizon + 1):
        width = horizon + 1 - depth
        west = ((center >> 1) ^ (center | neighbor)) & ((1 << width) - 1)
        recovered.append(west & 1)
        neighbor, center = center, west
    return recovered


def witness(row, onset, word, max_depth):
    """Return the earliest full-snapshot and earliest west-support discrepancies."""
    east = row >> (onset + 1)
    horizon = min(max_depth, max(onset + 1, len(word)))
    while True:
        west = forced_columns(east, word, horizon)
        def actual_west(depth):
            return (row >> (onset-depth)) & 1 if depth <= onset else 0
        first_difference = next((k for k, b in enumerate(west) if b != actual_west(k)), None)
        first_exterior = next((k for k in range(onset + 1, horizon + 1) if west[k]), None)
        if first_exterior is not None or horizon == max_depth:
            return first_difference, first_exterior
        horizon = min(max_depth, horizon * 2)


def direct_center(initial_black, horizon):
    """Independent forward evolution using sets in physical coordinates."""
    cells = set(initial_black)
    result = []
    for t in range(horizon + 1):
        result.append(int(0 in cells))
        if cells and t < horizon:
            cells = {i for i in range(min(cells)-1, max(cells)+2)
                     if (i-1 in cells) ^ ((i in cells) or (i+1 in cells))}
    return result


def exhaustive_west_check():
    """Every allowed west filling for small T, independently evolved forward."""
    rows = singleton_rows(4)
    tests = 0
    for onset, row in enumerate(rows):
        east = {k for k in range(1, onset+1) if (row >> (onset+k)) & 1}
        center = (row >> onset) & 1
        if center:
            east.add(0)
        traces = [direct_center(east | {-k for k in range(1, onset+1)
                                       if (west >> (k-1)) & 1}, 18)
                  for west in range(1 << onset)]
        for p in range(1, 5):
            for tail in product((0, 1), repeat=p-1):
                word = (center, *tail)
                _, exterior = witness(row, onset, word, 18)
                first_fail = [
                    next((k for k, b in enumerate(trace) if b != word[k % p]), 19)
                    for trace in traces]
                longest = max(first_fail)
                assert exterior == (longest if longest <= 18 else None)
                tests += 1
    return tests


def prior_visible_epoch_sample(east):
    """Reproduce W21's published parameters and its per-epoch visible words."""
    n, tested_starts = 64, 109
    visible = []
    for _ in range(tested_starts + n - 1):
        visible.append(str(east & 1))  # white boundary phase
        for bit in (0, 1):
            east = ((east << 1) | bit) ^ (east | (east >> 1))
    factors = {"".join(visible[start:start+n]) for start in range(tested_starts)}
    digest = sha256("".join(visible).encode()).hexdigest()
    assert len(factors) == 35
    assert digest == "da115de3f24e1897c5bf54080b8e2592288624946bc258bccd7bd2c09a850ae7"
    return {"epoch_factor_length": n, "epoch_starts": tested_starts,
            "distinct_visible_factors": len(factors), "visible_word_sha256": digest,
            "vocabulary_upper_bound_at_onset_7": 7 + 2*len(factors),
            "w21_guaranteed_snapshot_count": 140, "center_horizon": 350}


def grid(max_onset, max_period, max_depth):
    # Separate generation of reference rows is used solely as an independent
    # forward check. The witness function accepts just row(T) and word.
    rows = singleton_rows(max_onset + max(max_period, max_depth))
    center = [(row >> t) & 1 for t, row in enumerate(rows)]
    cases = []
    for onset in range(max_onset + 1):
        for period in range(1, max_period + 1):
            word = tuple(center[onset:onset+period])
            first, exterior = witness(rows[onset], onset, word, max_depth)
            expected = next((k for k in range(max_depth + 1)
                             if center[onset+k] != word[k % period]), None)
            assert first == expected
            if exterior is not None:
                assert first is not None and first <= exterior
            cases.append([onset, period, first, exterior])
    return cases


def make_report(max_onset, max_period, max_depth):
    cases = grid(max_onset, max_period, max_depth)
    checked = exhaustive_west_check()
    rows = singleton_rows(7)
    first, exterior = witness(rows[7], 7, (0, 1), max_depth)
    west = forced_columns(rows[7] >> 8, (0, 1), exterior if exterior else max_depth)
    example_east = {k for k in range(1, 8) if (rows[7] >> (7+k)) & 1}
    example_optimal_west = {-k for k in range(1, 8) if west[k]}
    # Check sharpness for the W21 example independently of the inverse recurrence.
    if exterior is not None:
        all_first_fails = []
        for filling in range(1 << 7):
            cells = example_east | {-k for k in range(1, 8) if filling & (1 << (k-1))}
            trace = direct_center(cells, exterior)
            all_first_fails.append(next(k for k, b in enumerate(trace) if b != k % 2))
        assert max(all_first_fails) == exterior
        optimal_trace = direct_center(example_east | example_optimal_west, exterior)
        assert next(k for k, b in enumerate(optimal_trace) if b != k % 2) == exterior
    differences = [r for r in cases if r[2] is not None]
    exteriors = [r for r in cases if r[3] is not None]
    largest_excess = max((e-t for t, _, _, e in exteriors), default=None)
    histogram = sorted(Counter(e-t for t, _, _, e in exteriors).items())
    return {
        "scope": "Finite integers, no Lean check or unbounded-period conclusion.",
        "rule": "left XOR (center OR right)", "seed": "black only at coordinate zero",
        "grid": {"onsets_inclusive": [0, max_onset], "periods_inclusive": [1, max_period],
                 "checked_depth_inclusive": max_depth,
                 "phase_word": "first p actual center bits beginning at T, repeated",
                 "case_columns": ["T", "p", "first_actual_discrepancy_offset",
                                  "first_forced_one_at_depth_greater_than_T"],
                 "cases": cases, "count": len(cases),
                 "actual_discrepancies": len(differences),
                 "exterior_obstructions": len(exteriors),
                 "exterior_depth_minus_T_histogram": histogram,
                 "greatest_exterior_depth_minus_T": largest_excess,
                 "cases_at_greatest_excess": [r for r in exteriors if r[3]-r[0] == largest_excess]},
        "w21_example": {"onset": 7, "period": 2, "phase_word": "01",
                        "actual_initial_east_sites": [k for k in range(1, 8)
                                                     if (rows[7] >> (7+k)) & 1],
                        "actual_west_by_depth_0_to_T": [(rows[7] >> (7-k)) & 1
                                                        for k in range(8)],
                        "reconstructed_west_by_depth": west,
                        "extremizing_initial_west_sites": sorted(example_optimal_west),
                        "first_actual_discrepancy_age": 7 + first if first is not None else None,
                        "first_west_support_obstruction_age": 7 + exterior if exterior is not None else None,
                        "reproduced_previous_sample": prior_visible_epoch_sample(rows[7] >> 8)},
        "validation": {"all_small_west_filling_test_cases": checked,
                       "all_small_west_filling_test_domain": "0<=T<=4, 1<=p<=4, all words with correct initial center, all 2^T west fillings, depth 18",
                       "actual_singleton_grid_forward_checked": len(cases),
                       "w21_west_fillings_forward_checked": 128 if exterior is not None else 0,
                       "witness_inputs": "row at onset, proposed word, max depth"},
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest()
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-onset", type=int, default=64)
    parser.add_argument("--max-period", type=int, default=32)
    parser.add_argument("--max-depth", type=int, default=256)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not (args.max_onset >= 0 and args.max_period >= 1 and args.max_depth >= 7):
        parser.error("nonnegative onsets, positive periods, and depth at least 7 required")
    report = make_report(args.max_onset, args.max_period, args.max_depth)
    data = json.dumps(report, separators=(",", ":"), sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(data, encoding="utf-8")
    else:
        print(data, end="")
