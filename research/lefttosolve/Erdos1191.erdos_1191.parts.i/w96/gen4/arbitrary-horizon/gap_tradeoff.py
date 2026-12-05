"""Replay the span-controlled construction of a Sidon block realizing prescribed gaps."""

import argparse
import json
from itertools import combinations, combinations_with_replacement

from gap_obstruction import cut_ruler


def repair_block(period, missing):
    points = []
    old_sums = set()
    for d in missing:
        k = len(points)
        internal_bound = (2*k + 3)*k*(k+1)//2 + 8*k
        limit = internal_bound + 2*k*(2*period+1)
        for x in range(limit, -1, -1):
            if any(abs(y-z) <= period for y in (x, x+d) for z in points):
                continue
            mixed = {y+z for y in (x, x+d) for z in points}
            doubles = {2*x, 2*x+d, 2*x+2*d}
            assert len(mixed) == 2*k
            if old_sums.isdisjoint(mixed | doubles) and mixed.isdisjoint(doubles):
                old_sums.update(mixed, doubles)
                points.extend((x, x+d))
                break
        else:
            raise ArithmeticError("all admitted positions failed")
    return sorted(points)


def construct(p, length):
    period = p*(p-1)
    original, missing, root, cut = cut_ruler(p, length)
    aux = repair_block(period, missing)
    translate = 2*period + max(aux, default=0) + 1
    gap_aux = {b-a for a,b in combinations(aux, 2)}
    assert {d for d in gap_aux if d <= period} == set(missing)
    marks = original + [translate+x for x in aux]
    assert marks == sorted(set(marks))
    size = len(marks)
    final_gaps = {b-a for a,b in combinations(marks, 2)}
    final_sums = {a+b for a,b in combinations_with_replacement(marks, 2)}
    assert len(final_sums) == size*(size+1)//2
    assert len(final_gaps) == size*(size-1)//2
    assert all(d in final_gaps for d in range(1, length+1))
    return {"prime":p, "length":length, "period":period, "primitive_root":root, "cut":cut,
            "missing_before_repair":len(missing), "base_marks":len(original),
            "repair_marks":len(aux), "final_marks":size, "max_mark":marks[-1],
            "unique_gaps":len(final_gaps), "unique_sums":len(final_sums)}, marks


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prime", type=int, default=31)
    ap.add_argument("--length", type=int, default=60)
    ap.add_argument("--show-marks", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        cases = [(3, 1), (7, 7), (11, 10), (17, 39), (31, 60), (53, 107),
                 (101, 217), (251, 589), (503, 1254)]
        print(json.dumps([construct(p, length)[0] for p,length in cases], indent=2))
    else:
        row, marks = construct(args.prime, args.length)
        if args.show_marks:
            row["marks"] = marks
        print(json.dumps(row, indent=2))
