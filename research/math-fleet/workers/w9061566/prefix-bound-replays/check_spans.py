"""Replay the table-independent cap-seven spacing certificates using exact integers."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(row, endpoint_loss=24):
    t = row["points"]
    diameter = row["min_diameter"] - 1
    if diameter < t - 1:
        return {"points": t, "min_diameter": diameter+1, "reason": "distinct coordinates"}
    pairs = t * (t - 1) // 2
    # There are at most three distinct two-element pairs at one sum. Counting
    # the available two-element pairs near each end further tightens this.
    capacity = sum(min(3, (min(s, 2*diameter-s)+1)//2) for s in range(1, 2*diameter))
    if pairs > capacity:
        return {"points": t, "min_diameter": diameter+1, "reason": "strict pair capacity",
                "strict_pairs": pairs, "capacity": capacity}

    w = row["window"]
    scale = row["scale"]
    u = row["mass_multiplier"]
    v = row["window_multiplier"]
    assert 2 <= w <= diameter and scale > 0 and v >= 0
    capacities = [min(t, w, diameter+1, i+1, diameter+w-i)
                  for i in range(diameter+w)]
    # Raising a coordinate from j-1 to j costs 2j-1. The cheapest total
    # cost is the sum of the required number of smallest marginal costs.
    marginal = sorted(2*j-1 for cap in capacities for j in range(1, cap+1))
    assert len(marginal) >= w*t
    occupancy_energy = sum(marginal[:w*t])
    window_minimum = (occupancy_energy - w*t + 1)//2

    difference_minimum = u*pairs + v*window_minimum
    for h in range(1, diameter+1):
        weight = u + v*max(0, w-h)
        cap = min(t-1, diameter+1-h)
        difference_minimum += min(scale*d*d - weight*d for d in range(cap+1))
    difference_maximum = scale * ((5*t*t+7*t-endpoint_loss)//2)
    assert difference_minimum > difference_maximum, (t, difference_minimum, difference_maximum)
    return {"points": t, "min_diameter": diameter+1, "reason": "sliding-window energy",
            "window": w, "minimum_weighted_differences": window_minimum,
            "scaled_lower_bound": difference_minimum, "scaled_upper_bound": difference_maximum,
            "strict_margin": difference_minimum-difference_maximum}


if __name__ == "__main__":
    rows = json.loads((ROOT / "span-certificates.json").read_text())
    assert [r["points"] for r in rows] == list(range(2, 30)) + [44, 48, 53, 54]
    print(json.dumps([check(row) for row in rows], indent=2))
