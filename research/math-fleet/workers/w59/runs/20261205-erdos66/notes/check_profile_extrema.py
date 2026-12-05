"""Check the balanced base-four phase extrema using exact rational arithmetic."""
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import accumulate
import json
from pathlib import Path
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def finite_digit_counts(depth):
    """Prefix[k] counts ordered digit pairs whose integer sum is below k."""
    counts = [1]
    for _ in range(depth):
        extended = [0] * (4 * (len(counts) - 1) + 3)
        for index, weight in enumerate(counts):
            start = 4 * index
            extended[start] += weight
            extended[start + 1] += 2 * weight
            extended[start + 2] += weight
        counts = extended
    prefix = list(accumulate([0] + counts))
    check(prefix[-1] == 4**depth, "finite pair total")
    return prefix


@cache
def periodic_cdf(x):
    """Exact infinite digit CDF, including eventually periodic arguments."""
    # The original value equals offset + scale * F(argument).
    argument, offset, scale = x, Q(0), Q(1)
    seen = {}
    while 0 < argument < Q(2, 3):
        if argument in seen:
            old_offset, old_scale = seen[argument]
            cycle_value = (offset - old_offset) / (old_scale - scale)
            return offset + scale * cycle_value
        seen[argument] = (offset, scale)
        digit, argument = divmod(4 * argument, 1)
        offset += scale * (Q(0), Q(1, 4), Q(3, 4))[digit]
        scale *= (Q(1, 4), Q(1, 2), Q(1, 4))[digit]
    return offset if argument <= 0 else offset + scale


def envelope(slope):
    if slope <= 1:
        return 1 - Q(2, 3) * slope
    return max(Q(0), 1 - Q(2, 3) * slope,
               (1 - slope) / 4 + envelope(slope / 2) / 2)


def main():
    depth = 6
    grid = 4**depth
    denominator = 4 * grid
    prefix = finite_digit_counts(depth + 1)

    @cache
    def cdf(x):
        scaled = x * denominator
        if scaled.denominator != 1:
            return periodic_cdf(x)
        index = max(0, min(scaled.numerator, len(prefix) - 1))
        value = Q(prefix[index], denominator)
        # The omitted digit tail lies below 1/denominator and has no atom at 0.
        return value

    def u(t):
        return cdf(t) + 2 * cdf(t - 1) + cdf(t - 2)

    for i in range(denominator + 1):
        x = Q(i, denominator)
        check(cdf(x) == periodic_cdf(x), "finite and periodic CDF differ")
    check(periodic_cdf(Q(1, 3)) == Q(1, 2), "recurring digit 1")
    check(periodic_cdf(Q(5, 12)) == Q(3, 4), "first-digit-one endpoint")

    special = {Q(17, 12), Q(17, 6)}
    phases = sorted({Q(i, grid) for i in range(grid, 4 * grid + 1)} | special)
    base = [(t, u(t), u(t / 2)) for t in phases]

    def verify_case(weight, minimum, maximum, min_phase, max_phase):
        # Only the self term is enclosed. The mixed term is constant.
        rows = [(t, xx + weight * yy) for t, xx, yy in base]
        samples = {t: numerator / t for t, numerator in rows}
        check(samples[min_phase] == minimum, "minimum witness")
        check(samples[max_phase] == maximum, "maximum witness")
        check(min(samples.values()) == minimum, "sample below minimum")
        check(max(samples.values()) == maximum, "sample above maximum")
        min_lower = min(n_left / right for (left, n_left), (right, _) in zip(rows, rows[1:]))
        max_upper = max(n_right / left for (left, _), (right, n_right) in zip(rows, rows[1:]))
        check(all(n1 <= n2 for (_, n1), (_, n2) in zip(rows, rows[1:])),
              "nonmonotone cumulative numerator")
        check(0 <= minimum - min_lower < Q(1, 500), "minimum grid enclosure")
        check(0 <= max_upper - maximum < Q(1, 500), "maximum grid enclosure")
        return {
            "coefficient_of_yy": str(weight),
            "minimum_witness": [str(min_phase), str(minimum)],
            "maximum_witness": [str(max_phase), str(maximum)],
            "rigorous_grid_minimum_interval": [str(min_lower), str(minimum)],
            "rigorous_grid_maximum_interval": [str(maximum), str(max_upper)],
        }

    symmetric = verify_case(2, Q(5, 2), Q(54, 17), Q(1), Q(17, 12))
    squares = verify_case(1, Q(7, 4), Q(42, 17), Q(1), Q(17, 12))
    symmetric["mixed_term"] = "2*sqrt(2)"
    squares["mixed_term"] = "2"
    squares["total_minimum"] = str(2 + Q(7, 4))
    squares["total_maximum"] = str(2 + Q(42, 17))
    squares["total_ratio"] = str((2 + Q(42, 17)) / (2 + Q(7, 4)))
    squares["exceptional_fraction_at_minimum"] = str(1 - 2 / (2 + Q(7, 4)))
    squares["exceptional_fraction_at_maximum"] = str(1 - 2 / (2 + Q(42, 17)))
    support = {Q(27, 17): Q(3, 34), Q(21, 17): Q(4, 17), Q(2): Q(0)}
    check(all(envelope(k) == v for k, v in support.items()), "support-function recurrence")

    print(json.dumps({
        "command": "python3 check_profile_extrema.py",
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "python": sys.version.split()[0],
        "exit_status": 0,
        "grid_denominator": grid,
        "phase_points": len(phases),
        "intervals": len(phases) - 1,
        "finite_cdf_denominator": denominator,
        "finite_vs_periodic_cdf_comparisons": denominator + 1,
        "cdf_at_1_over_3": str(periodic_cdf(Q(1, 3))),
        "cdf_at_5_over_12": str(periodic_cdf(Q(5, 12))),
        "extra_rational_phases": [str(t) for t in sorted(special)],
        "symmetric_weights": symmetric,
        "original_square_masks": squares,
        "exact_support_recurrence": {str(k): str(v) for k, v in support.items()},
        "scope": "The interval enclosures cover every real phase from 1 to 4. Exact sharpness beyond grid precision uses the analytic support-function proofs.",
    }, indent=2))


if __name__ == "__main__":
    main()
