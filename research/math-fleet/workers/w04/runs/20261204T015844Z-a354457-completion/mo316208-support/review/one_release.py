"""Independent two-moment check for losing exactly one frozen arc."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations

from reciprocal_obstruction import source_data


def run():
    frozen, free_out, free_in = source_data()
    totals = Counter()
    per_edge = []
    for old_a, old_b in frozen:
        outs = sorted(free_out + ([old_a] if old_a >= 0 else []))
        ins = sorted(free_in + ([old_b] if old_b >= 0 else []))
        raw = {(a, b): (Fraction(1, 2 * (b-a)), Fraction(a+b, 4*(b-a)))
               for a in outs for b in ins if a != b}
        target0, target1 = raw.get((old_a, old_b), (0, 0))
        # Net new long orientation is always +1, including when removing a
        # long arc. Its positive or negative orientation is already subtracted.
        target1 -= 1
        count = Counter()
        for n in range(min(len(ins), len(outs)) + 1):
            for rows in combinations(outs, n):
                for cols in permutations(ins, n):
                    H = list(zip(rows, cols))
                    if any(a == b for a, b in H):
                        continue
                    count['all_injective'] += 1
                    if (old_a, old_b) in H:
                        continue
                    count['without_restoring_hh'] += 1
                    if sum(raw[e][0] for e in H) != target0:
                        continue
                    count['first_moment'] += 1
                    if sum(raw[e][1] for e in H) == target1:
                        count['second_moment'] += 1
        assert count['second_moment'] == 0
        per_edge.append({'edge': [old_a,old_b], **count})
        totals.update(count)
    print(json.dumps({'frozen_arcs_tried': len(frozen), 'total': dict(totals),
                      'both_moment_survivors': 0, 'per_edge': per_edge}, indent=2))


if __name__ == '__main__':
    run()
