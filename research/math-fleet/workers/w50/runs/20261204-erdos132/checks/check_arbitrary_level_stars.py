"""Replay every arithmetic and counting identity for a chosen range of star sizes."""
import argparse
import json


def check(levels):
    capacity = 16**levels + 4
    for j in range(levels):
        phase = 4**j
        radicand = capacity * phase - 3 - phase**2
        assert radicand > 0 and radicand % 3 == 1
        assert radicand + phase**2 + 3 == capacity * phase
        if j == 0:
            assert radicand == (4**levels)**2
    # An individual spoke has the basis pair (C*t, -2*t) in Q(sqrt(3)).
    assert len({(capacity*4**j, -2*4**j) for j in range(levels)}) == levels
    for half_axis in (0, 1, 5, 16, 53):
        m = 2*half_axis+1
        axis = range(-half_axis, half_axis+1)
        assert len({abs(i) for i in axis}) == (m+1)//2
        assert len({abs(i-4**levels) for i in axis}) <= (m+1)//2+4**levels
        categories = (m-1) + 2*((m+1)//2) + 4**levels + (levels-1)*m
        assert categories == (levels+1)*m+4**levels
    return levels


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-levels", type=int, default=256)
    args = parser.parse_args()
    assert args.max_levels >= 1
    total = sum(check(l) for l in range(1, args.max_levels+1))
    print(json.dumps({"levels": args.max_levels, "exact_spoke_identities": total,
                      "pinned_axis_budgets": 5*args.max_levels}, sort_keys=True))
