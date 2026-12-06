"""Replay the square and reciprocal inequalities using integer arithmetic."""
import json
from math import isqrt
from time import perf_counter

def audit(limit, parameters):
    checked = 0
    worst_square_margin = None
    smallest_count_margin = None
    for s in parameters:
        previous = None
        for p in range(s, limit+1):
            first = p*p-p//2+1
            last = p*p-p//2+p//s
            count = last-first+1
            assert count == p//s > 0
            assert (p-1)**2 < first <= last <= p*p
            assert previous is None or previous < first
            previous = last
            # sqrt(last) <= p+1-(5/4-1/s) tested with exact numerator.
            square_margin = (4*s*p-s+4)**2-(4*s)**2*last
            count_margin = 2*s*count-p
            assert square_margin >= 0 and count_margin >= 0
            worst_square_margin = square_margin if worst_square_margin is None else min(worst_square_margin, square_margin)
            smallest_count_margin = count_margin if smallest_count_margin is None else min(smallest_count_margin, count_margin)
            checked += 1
    return dict(order_limit=limit, parameters=parameters, integer_bands_checked=checked,
                smallest_square_margin=worst_square_margin,
                smallest_count_margin=smallest_count_margin, outcome="passed")

if __name__ == "__main__":
    print(json.dumps(audit(8192, list(range(4,129))+[256,512,1024,4096]), indent=2))
