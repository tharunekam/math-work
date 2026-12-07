"""Exact one-mark repair costs by matching the insertion collisions of a Sidon ruler."""
from collections import defaultdict
from importlib import import_module
import argparse
import csv
from pathlib import Path

conflicts = import_module("h11-insertion").conflicts


def regular_repair(rows, allowed):
    """Match pairs of collisions that share a deletable mark."""
    options = [set(row) & allowed for row in rows]
    if any(not indices for indices in options):
        return None
    incidence = defaultdict(list)
    for row, indices in enumerate(options):
        for index in indices:
            incidence[index].append(row)
    neighbors = {v: set() for v in range(len(rows))}
    witness = {}
    for index, vertices in sorted(incidence.items()):
        if len(vertices) > 2:
            raise ValueError("An old mark occurs in more than two regular collisions")
        if len(vertices) == 2:
            a, b = vertices
            neighbors[a].add(b)
            neighbors[b].add(a)
            witness.setdefault((a, b), index)

    def erase(v):
        for u in neighbors.pop(v):
            neighbors[u].discard(v)

    matching = []
    while neighbors:
        v = min(neighbors, key=lambda t: (len(neighbors[t]), t))
        if not neighbors[v]:
            erase(v)
        elif len(neighbors[v]) == 1:
            # Some maximum matching pairs a leaf with its sole neighbor.
            u = next(iter(neighbors[v]))
            matching.append((v, u))
            erase(v)
            erase(u)
        else:
            # Every residual component is a cycle, since it has min degree
            # two and the original orientation has outdegree at most one.
            if any(len(adj) != 2 for adj in neighbors.values()):
                raise ValueError("The collision graph is not a pseudoforest")
            cycle = [v]
            previous, curr = v, min(neighbors[v])
            while curr != v:
                cycle.append(curr)
                previous, curr = curr, next(q for q in neighbors[curr] if q != previous)
            matching.extend(zip(cycle[::2], cycle[1::2]))
            for u in cycle:
                erase(u)
    assigned = {v for edge in matching for v in edge}
    deleted = {witness[tuple(sorted(edge))] for edge in matching}
    deleted.update(min(indices) for v, indices in enumerate(options) if v not in assigned)
    if len(deleted) != len(rows)-len(matching) or any(not (d & deleted) for d in options):
        raise ValueError("Matching and covering witnesses disagree")
    return deleted


def optimum(rows, n, allowed):
    regular = [e for e in rows if e[0] != n]
    mids = [set(e[1:]) for e in rows if e[0] == n]
    if len(mids) > 1:
        raise ValueError("Two distinct old pairs realize the same midpoint")
    # One endpoint is compulsory when the unique midpoint collision exists.
    branches = [set()] if not mids else [{i} for i in sorted(mids[0] & allowed)]
    best = None
    for fixed in branches:
        remaining = [e for e in regular if fixed.isdisjoint(e)]
        extra = regular_repair(remaining, allowed-fixed)
        if extra is not None:
            chosen = sorted(extra | fixed)
            if best is None or (len(chosen), chosen) < (len(best), best):
                best = chosen
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("marks", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    marks = list(map(int, args.marks.read_text().split()))
    n = len(marks)
    with args.output.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["inserted_mark", "regular_collisions", "midpoint_collision",
                         "free_deletions", "deletions_above_inserted_mark"])
        for x, rows in conflicts(marks):
            free = optimum(rows, n, set(range(n)))
            late = optimum(rows, n, {i for i, y in enumerate(marks) if y > x})
            if free is None:
                raise ValueError("Removing all old marks always suffices")
            midpoint = int(any(t[0] == n for t in rows))
            writer.writerow([x, len(rows)-midpoint, midpoint, len(free),
                             "infeasible" if late is None else len(late)])


if __name__ == "__main__":
    main()
