"""Independent finite audit of the maximum number of eligible Fibonacci shifts in a short window."""
from bisect import bisect_left, bisect_right
from hashlib import sha256
from itertools import product
import json


def fib_table(last):
    f = [0, 1]
    for _ in range(2, last + 1):
        f.append(f[-1] + f[-2])
    return f


def shifts(f, ordinary, square):
    return sorted({
        f[s] + f[t] ** 2
        for s, t in product(ordinary, square)
        if f[s] % 2 or f[t] % 2
    })


def last_failure_below(end, f, ordinary_coefficient):
    values = shifts(f, range(2, 80), range(2, 80))
    ordinary = f[2:80]
    square = [x * x for x in ordinary]
    # A count of shifts below x increases at shift+1, whereas each
    # center count includes equality. Check the complete integer interval
    # between consecutive breakpoints by retaining the last invalid integer.
    events = sorted({1, end} | {v for v in ordinary + square if 1 <= v < end}
                    | {v + 1 for v in values if 1 <= v + 1 < end})
    last_invalid = None
    minimum_from_191 = None
    for left, right in zip(events, events[1:]):
        prefix = bisect_left(values, left)
        cost = (ordinary_coefficient * bisect_right(square, left)
                + 2 * bisect_right(ordinary, left))
        margin = prefix - cost
        if margin <= 0:
            last_invalid = right - 1
        if right > 191:
            minimum_from_191 = margin if minimum_from_191 is None else min(margin, minimum_from_191)
    return {"last_failing_integer": last_invalid, "minimum_margin_from_191": minimum_from_191,
            "number_of_intervals": len(events) - 1}


def run():
    f = fib_table(80)
    values = shifts(f, range(2, 33), range(2, 17))
    assert len(values) == 394
    widths = []
    for width in range(1, 191):
        # A nonempty maximizing interval can move right to its first occupied point.
        largest = max(bisect_left(values, point + width) - j for j, point in enumerate(values))
        prefix = bisect_left(values, 2 + width)
        assert largest == prefix
        widths.append(largest)
    spans = [min(values[i + offset] - values[i] for i in range(len(values) - offset))
             for offset in range(len(values))]
    assert all(span == values[j] - 2 for j, span in enumerate(spans))
    assert spans[47] == 201
    expected_small = {"three_centers": 170, "four_centers": 190}
    bounds = {}
    for label, coefficient in (("three_centers", 3), ("four_centers", 4)):
        limit = f[64 if coefficient == 3 else 79]
        result = last_failure_below(limit, f, coefficient)
        assert result["last_failing_integer"] == expected_small[label]
        assert result["minimum_margin_from_191"] > 0
        bounds[label] = {"upper_endpoint_excluded": str(limit), **result}
    fixed_t = [t for t in range(2, 17) if f[t] % 2]
    assert fixed_t == [2, 4, 5, 7, 8, 10, 11, 13, 14, 16]
    assert f[31] > f[16] ** 2
    assert (10 * (64 - 32), 5 * (64 - 1)) == (320, 315)
    assert (10 * (79 - 32), 6 * (79 - 1)) == (470, 468)
    canonical = json.dumps(values, separators=(",", ":")).encode("ascii")
    return {"rectangle_points": len(values), "rectangle_sha256": sha256(canonical).hexdigest(),
            "maxima_for_widths_1_to_190": widths, "certified_span_offsets": len(spans),
            "span_pairs_checked": len(values) * (len(values) + 1) // 2, "minimum_span_of_48_points": spans[47], "finite_prefix_margins": bounds,
            "ordinary_row_start": 32, "fixed_square_indices": fixed_t,
            "row_spacing_lower_bound": f[31], "largest_square_offset": f[16] ** 2}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
