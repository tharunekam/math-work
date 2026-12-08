"""Independently group corner labels and reconcile the two enumeration logs.

With --original DIRECTORY, also reconcile the six historical Z3 logs.
This checker uses only the Python standard library.
"""
import argparse
import ast
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from random import Random
import re

HERE = Path(__file__).resolve().parent
MASKS = (3, 5, 6, 7)
CYCLE = (0, 1, 3, 2)


def canonical(corners):
    # Label a deficient corner by which outgoing direction is absent; 7 is fixed.
    # External permutations become arbitrary renamings of the other three labels.
    def first_appearance(seq):
        names = {7: 7}
        for item in seq:
            if item not in names:
                names[item] = MASKS[len(names) - 1]
        return tuple(names[item] for item in seq)

    return min(
        first_appearance([corners[CYCLE[(start + step * j) % 4]] for j in range(4)])
        for start in range(4)
        for step in (-1, 1)
    )


def case_partition():
    classes = defaultdict(list)
    for labels in product(MASKS, repeat=4):
        classes[canonical(labels)].append(labels)
    ordered = sorted((min(group), group) for group in classes.values())
    counts = Counter(sum(m != 7 for m in rep) for rep, _ in ordered)
    assert sorted(counts.items()) == [(0, 1), (1, 1), (2, 4), (3, 4), (4, 6)]
    return ordered


def read_log(path):
    lines = path.read_text().splitlines()
    assert lines[0] == ("corners charge_lt_4 stable_corners compatible_rows "
                        "consistent_edges stable_graphs positive")
    split = lines.index("Defect histogram (D, count)")
    rows = {}
    histogram = {}
    for line in lines[1:split]:
        name, *entries = line.split()
        s = tuple(map(int, name))
        assert s not in rows and len(entries) == 6
        rows[s] = tuple(map(int, entries))
    for line in lines[split + 1:]:
        d, n = map(int, line.split())
        assert d not in histogram and n > 0
        histogram[d] = n
    assert sum(r[-2] for r in rows.values()) == sum(histogram.values())
    assert sum(r[-1] for r in rows.values()) == sum(n for d,n in histogram.items() if d > 0)
    return rows, histogram


def check_original(directory, classes):
    observed = {}
    for path in directory.glob("n5orbits*.log"):
        for line in path.read_text().splitlines():
            match = re.fullmatch(r"(\d+) \(([3567]), ([3567]), ([3567]), ([3567])\) (\d+) (\w+)", line)
            assert match, line
            index, *rest = match.groups()
            k = int(index)
            assert k not in observed
            observed[k] = tuple(map(int,rest[:4])), int(rest[4]),rest[5]
    assert sorted(observed) == list(range(16))
    for k, (rep, group) in enumerate(classes):
        assert observed[k] == (rep, len(group), "unknown" if k == 15 else "unsat")

    # Group square-edge sets by geometry, using a cyclic order on the four edges.
    # Bits in the original log enumerate horizontal, horizontal, vertical, vertical.
    edge_cycle = (0, 3, 1, 2)
    def cycle_class(mask):
        if mask.bit_count() == 2:
            return "adjacent" if any(mask >> edge_cycle[j] & mask >> edge_cycle[(j+1)%4] & 1
                                     for j in range(4)) else "opposite"
        return str(mask.bit_count())
    by_class = defaultdict(list)
    for pattern in range(15):
        by_class[cycle_class(pattern)].append(pattern)
    expected = sorted((min(group), len(group), "unsat") for group in by_class.values())
    top = {}
    for path in directory.glob("n5final*.log"):
        for line in path.read_text().splitlines():
            i, m, size, status = line.split()
            assert int(i) not in top
            top[int(i)] = int(m), int(size), status
    assert sorted(top) == list(range(5)) and [top[k] for k in range(5)] == expected
    print("Original logs cover 15 direct unsat orbits and the 5 residual unsat classes.")


def check_pinned_inputs(directory):
    assignments = {}
    for node in ast.parse((directory / "validate_encoding.py").read_text()).body:
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
            assignments[node.targets[0].id] = node.value
    examples = ast.literal_eval(assignments["examples"])
    rng = Random(ast.literal_eval(assignments["rng"].args[0]))

    # Represent each undirected edge by its pair of endpoints. In each face
    # slots 0,1 are parallel and slots 2,3 are parallel.
    def edge(u,d):
        return tuple(sorted((u, u ^ (1 << d))))

    def face_value(face, chosen):
        flags = [e in chosen for e in face]
        if all(flags):
            return None
        if not any(flags):
            return 1
        return -int(flags in ([True,True,False,False], [False,False,True,True]))

    for n, initial in examples.items():
        faces = [tuple(edge(w,d) for w,d in ((v,i),(v^(1<<j),i),(v,j),(v^(1<<i),j)))
                 for i,j in combinations(range(n),2) for v in range(1<<n)
                 if not v & ((1<<i)|(1<<j))]
        categories = [0,0,0]
        for k in range(16):
            masks = list(initial)
            if k:
                for _ in range(1 + k % 5):
                    d = rng.randrange(n)
                    t = rng.randrange(1<<(n-1))
                    masks[d] ^= 1 << t
            graph = {edge(v,d) for d in range(n) for v in range(1<<n) if not v>>d&1
                     and masks[d] >> ((v & ((1<<d)-1)) | ((v>>(d+1))<<d)) & 1}
            if any(face_value(f,graph) is None for f in faces):
                categories[0] += 1
                continue
            improved = False
            for v in range(1<<n):
                star = {edge(v,d) for d in range(n)}
                local = [f for f in faces if any(e in star for e in f)]
                cost = sum(face_value(f,graph) for f in local)
                size = len(star & graph)
                for m in range(1<<n):
                    degree = m.bit_count()
                    if degree < size:
                        continue
                    replacement = (graph-star) | {edge(v,d) for d in range(n) if m>>d&1}
                    values = [face_value(f,replacement) for f in local]
                    if None not in values and (degree>size or sum(values)<cost):
                        improved = True
                        break
                if improved:
                    break
            categories[1 if improved else 2] += 1
        assert categories == {4:[9,6,1], 5:[10,5,1], 6:[8,7,1]}[n]
        print("Pinned inputs", n, "full square / unstable / stable", *categories)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path)
    parser.add_argument("--all-corners", type=Path, help="Optional unsymmetrized exhaust log")
    args = parser.parse_args()
    classes = case_partition()
    rows, hist = read_log(HERE / "verified-representatives.log")
    assert len(rows) == len(classes) == 16 and set(rows) == {rep for rep,_ in classes}
    assert max(hist) == -2
    totals = [sum(row[i] for row in rows.values()) for i in range(6)]
    print("16 representatives, stage totals", *totals)
    if args.all_corners:
        all_rows, all_hist = read_log(args.all_corners)
        assert len(all_rows) == 256 and max(all_hist) == -2
        for rep, group in classes:
            assert all(all_rows[s] == rows[rep] for s in group)
        totals = [sum(row[i] for row in all_rows.values()) for i in range(6)]
        print("All 256 corner labelings, stage totals", *totals)
    if args.original:
        check_original(args.original, classes)
        check_pinned_inputs(args.original)


if __name__ == "__main__":
    main()
