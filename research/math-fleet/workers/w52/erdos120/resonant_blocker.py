"""Exact certificate for a single periodic interval at five prescribed slopes."""
from fractions import Fraction as F
import json


def maxgap(values):
    ordered = sorted(v % 1 for v in values)
    return max([b-a for a,b in zip(ordered,ordered[1:])] + [1+ordered[0]-ordered[-1]])


def construct():
    count, bits = 7, 10
    exponents = [2**n for n in range(4, 4+count)]
    alpha = sum(((2**bits * j)//count) << (e-bits) for j,e in enumerate(exponents))
    frequency = 2*alpha
    scales = [F(1,2), F(1), F(3,2), F(2), F(-1)]
    phases = [F(alpha, 2**e) % 1 for e in exponents]
    assert all(abs(phase - F(j,count)) < F(1,2**bits) for j,phase in enumerate(phases))
    max_coordinate = F(1,2**exponents[0])
    slope_radius = F(1,2**bits) / (frequency * max_coordinate)
    target_width = F(1,count) + F(2*(4+1),2**bits)
    entries = []
    for s in scales:
        gap = maxgap([s * frequency / 2**e for e in exponents])
        # Each point moves at most 2^-bits throughout this continuous window.
        assert gap + F(2,2**bits) <= target_width
        entries.append({"center": str(s), "maximum_circular_gap_at_center": str(gap)})
    return {"sequence": "2^(-2^n)", "sample_indices": list(range(4,4+count)),
            "frequency": str(frequency), "period": str(F(1,frequency)),
            "normalized_hole": ["0", str(target_width)],
            "common_slope_radius": str(slope_radius),
            "centers": entries, "all_translations": True,
            "verification": "exact circular gap plus uniform displacement bound"}


if __name__ == "__main__":
    print(json.dumps(construct(), indent=2))
