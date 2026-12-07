"""Finite portions of the all-length maximum occupancy theorem. All intervals have H integer sites."""
from bisect import bisect_left, bisect_right
import json


def fibonacci(n):
    f = [0, 1]
    while len(f) <= n:
        f.append(f[-1] + f[-2])
    return f


def shifts(f, smax, tmax):
    return sorted({f[s] + f[t] ** 2 for s in range(2, smax + 1)
                   for t in range(2, tmax + 1) if s % 3 or t % 3})


def run():
    f = fibonacci(66)
    small = shifts(f, 32, 16)
    assert len(small) == 394 and f[12] <= 190 < f[13]
    assert f[16] ** 2 + 190 < f[31]
    maxima = []
    for h in range(191):
        target = bisect_left(small, 2+h)
        largest = max(bisect_left(small, x+h)-i for i, x in enumerate(small))
        assert largest == target
        maxima.append(largest)
    # All actual summands below F64 are contained in this grid. Check only the
    # first length and subsequent jumps of the nondecreasing shell upper bound.
    end = f[64]
    prefix = shifts(f, 64, 34)
    linear = f[2:65]
    square = [v*v for v in f[2:35]]
    assert f[65] >= end and f[35] ** 2 >= end
    cutoffs = sorted({191, *(v for v in linear + square if 191 <= v < end)})
    margins = []
    for a in cutoffs:
        count = bisect_left(prefix, a)
        bound = 4*bisect_right(square,a) + 2*bisect_right(linear,a)
        assert count > bound
        margins.append([a, count, bound])
    assert bisect_left(prefix, 190) == 4*bisect_right(square,190)+2*bisect_right(linear,190)
    # Check the algebraic induction base used for every n >= 64.
    # At h >= 16, h-1-floor(h/3) >= h/2, and
    # (2h-1)h/2 > 16h+10 once h >= 18, but not for h=16 or 17.
    # Use the stronger inequality 3 count >= 2h-3 throughout.
    assert (2*16-1)*(2*16-3) > 3*(16*16+10)
    return {"rectangle":{"s_max":32,"t_max":16,"distinct":len(small)},
            "exact_window_maxima_0_through_190":maxima, "shell_breakpoints":margins,
            "analytic_range_from":end, "analytic_first_index":64,
            "lower_margin_at_191":margins[0][1]-margins[0][2]}
if __name__=="__main__":
    print(json.dumps(run(),separators=(",",":")))
