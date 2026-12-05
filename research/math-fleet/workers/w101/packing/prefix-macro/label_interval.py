"""Test every nonempty subset of a consecutive label interval for a square tiling."""
import argparse
import json
from collections import Counter
from math import isqrt
from survey import full_lines_fit, inventories, partition_tiles, prefix_area, solve_boards


def high_only(solver, prefix, n, budget):
    boards = []
    masks = []
    tested = 0
    total = prefix_area(n) - prefix_area(prefix)
    for side in range(2, isqrt(total)+1, 2):
        if side <= prefix+1:
            continue
        for mask in inventories(prefix, n, side*side):
            tested += 1
            chosen, _ = partition_tiles(n, prefix, mask)
            if full_lines_fit(chosen,side):
                boards.append((side, chosen))
                masks.append(mask)
    result=solve_boards(solver,boards,budget)
    unresolved=[]
    witnesses=[]
    for i,(status,nodes,placement) in result.items():
        if status<0:
            unresolved.append((boards[i][0], masks[i]))
        elif status==1:
            witnesses.append((boards[i][0], masks[i],placement))
    return dict(interval=[prefix+1,n], square_area_masks=tested, line_compatible=len(boards),
                outcomes=Counter(a[0] for a in result.values()),
                visits=sum(a[1] for a in result.values()),unresolved=unresolved,witnesses=witnesses)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver")
    parser.add_argument("--first", type=int, default=35)
    parser.add_argument("--last", type=int, default=52)
    parser.add_argument("--budget", type=int, default=1000000)
    args = parser.parse_args()
    if args.first <= 0 or args.last < args.first or args.budget <= 0:
        parser.error("Expected a positive label interval and a positive budget.")
    if args.last-args.first >= 30 or isqrt(prefix_area(args.last)-prefix_area(args.first-1))>256:
        parser.error("The interval exceeds the fixed-inventory solver limits.")
    print(json.dumps(high_only(args.solver, args.first-1, args.last, args.budget)))
