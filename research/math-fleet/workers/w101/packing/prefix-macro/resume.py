"""Continue a fixed-prefix survey at a higher per-board search budget."""
import argparse
import json
from collections import Counter
from survey import partition_tiles, solve_boards


def resume(solver, configurations, budget):
    outside_boards = {}
    inside_boards = []
    outer_indices = []
    for n, prefix, width, height, outer, inner, mask in configurations:
        outside, inside = partition_tiles(n, prefix, mask)
        outside_key = (outer, tuple(outside))
        outer_indices.append(outside_boards.setdefault(outside_key, len(outside_boards)))
        inside_boards.append((inner, [(width, height, 0), *inside]))
    # Solve the inner board first. The fixed macro often excludes all its placements.
    inner_results = solve_boards(solver, inside_boards, budget)
    exterior_needed = sorted({outer_indices[i] for i in range(len(configurations))
                              if inner_results[i][0] != 0})
    exterior = list(outside_boards)
    actual = solve_boards(solver, [exterior[i] for i in exterior_needed], budget)
    outer_results = {key: actual[index] for index, key in enumerate(exterior_needed)}
    left, found = [], []
    for index, case in enumerate(configurations):
        b = inner_results[index]
        if b[0] == 0:
            continue
        a = outer_results[outer_indices[index]]
        if a[0] == b[0] == 1:
            found.append((case, a[2], b[2]))
        elif a[0] != 0:
            left.append(case)
    return {
        'starting_assignments': len(configurations),
        'inner_counts': Counter(a[0] for a in inner_results.values()),
        'inner_nodes': sum(a[1] for a in inner_results.values()),
        'outer_counts': Counter(a[0] for a in outer_results.values()),
        'outer_nodes': sum(a[1] for a in outer_results.values()),
        'unresolved': left, 'witnesses': found,
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver")
    parser.add_argument("checkpoint")
    parser.add_argument("--budget", type=int, default=500000)
    args = parser.parse_args()
    with open(args.checkpoint, encoding="utf-8") as stream:
        pending = json.load(stream)["unresolved"]
    print(json.dumps(resume(args.solver, pending, args.budget)))
