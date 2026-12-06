"""Exhaust the exact rounded black-run criterion on small periods."""
import json


def replay(ceiling=1500):
    largest = -10**6
    extrema = []
    rejected = outside = 0
    by_gap = [-10**6] * 20
    for p in range(1, ceiling + 1):
        for r in range(p):
            g = p - r
            j = (g + 3) // 4
            if 7 * j - j // 5 + 2 <= r:
                rejected += 1
                continue
            outside += 1
            margin = 27 * r - 17 * p
            by_gap[g % 20] = max(by_gap[g % 20], margin)
            if margin > largest:
                largest, extrema = margin, [[p, r]]
            elif margin == largest and len(extrema) < 10:
                extrema.append([p, r])
    assert largest == 69 and extrema[0] == [42, 29]
    return dict(periods_checked=[1, ceiling], proper_runs=outside + rejected,
                excluded_by_rounded_shield=rejected, outside_criterion=outside,
                largest_27r_minus_17P_outside_criterion=largest,
                first_extremizers=extrema, maxima_by_gap_mod_20=by_gap)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
