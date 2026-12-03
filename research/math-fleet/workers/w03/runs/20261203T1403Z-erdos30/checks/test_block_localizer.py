"""Test the known pair-marginal construction against a degree-3 localizer.

For an actual Sidon set, r_d=sum_i x_i*x_{i+d} is at most one, so
E[x_z*r_d] <= E[x_z] for every distribution supported on Sidon sets.
The construction here is the earlier pair-marginal countermodel in the brief,
not a Sidon construction. Exact rational violations diagnose which relaxation
layers it fails. Nothing here gives a Sidon asymptotic bound.
"""

from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import json


def expected_localizer(t, d, z):
    B = t*t*(t+1)+1
    N = t*B
    r = t+1
    assert 0 <= z < N and 0 < d < N
    p = Fraction(r, B)
    probability = {
        "2": Fraction(r*(r-1), B*(B-1)),
        "11": p*p,
        "3": Fraction(r*(r-1)*(r-2), B*(B-1)*(B-2)),
        "21": Fraction(r*(r-1), B*(B-1))*p,
        "111": p*p*p,
    }
    pair_counts, joint_counts = Counter(), Counter()
    # Partition offsets differing by B merely relabel blocks. A uniform offset
    # in 0,...,B-1 is therefore exactly the uniform cyclic partition law.
    for offset in range(B):
        block = [((i-offset) % N)//B for i in range(N)]
        bz = block[z]
        for i in range(N-d):
            bi, bj = block[i], block[i+d]
            pair_type = "2" if bi == bj else "11"
            pair_counts[pair_type] += 1
            if z == i or z == i+d:
                joint_type = pair_type
            elif bi == bj == bz:
                joint_type = "3"
            elif bi == bj or bi == bz or bj == bz:
                joint_type = "21"
            else:
                joint_type = "111"
            joint_counts[joint_type] += 1
    expected_r = sum(count*probability[k] for k, count in pair_counts.items())/B
    expected_xr = sum(count*probability[k] for k, count in joint_counts.items())/B
    return {
        "t": t, "B": B, "N": N, "r": r, "k": t*r,
        "d": d, "z": z,
        "E_r_d": str(expected_r),
        "E_x_z": str(p),
        "E_x_z_r_d": str(expected_xr),
        "violation_margin": str(expected_xr-p),
        "pair_cap_passes": expected_r <= 1,
        "degree3_localizer_passes": expected_xr <= p,
        "partition_pair_types": dict(pair_counts),
        "partition_joint_types": dict(joint_counts),
    }


def main():
    results = []
    for t in range(2, 7):
        B = t*t*(t+1)+1
        N = t*B
        for z in sorted({0, N//2, B//2}):
            results.append(expected_localizer(t, 1, z))
    report = {
        "checked_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Exact finite test of the prior pair-marginal countermodel; not a Sidon set and not an asymptotic bound.",
        "necessary_Sidon_localizer": "E[x_z*r_d] <= E[x_z], r_d=sum_{i=0}^{N-d-1} x_i*x_{i+d}",
        "results": results,
        "violations": [x for x in results if not x['degree3_localizer_passes']],
    }
    path = Path(__file__).resolve().parent/'block-localizer-results.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({"cases": len(results), "violations": len(report['violations']),
                      "first_violation": next(iter(report['violations']), None)}, indent=2))


if __name__ == '__main__':
    main()
