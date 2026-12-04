"""Build representatives of three diagonal triples, or two diagonal triples and one grid."""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
from urllib.request import urlopen

URL = "https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des"
DIGEST = "3c3878855f3715d60b2cc58bc3adf8585ac5015550c312f82fbfe93457541ea2"


def automorphisms(record, lines):
    text = re.search(r"autGroup := Group\( \[ (.*?) \] \)", record, re.S)[1]
    generators = []
    for cycles in text.split("), ("):
        perm = list(range(13))
        for cycle in cycles.strip("()").split(")("):
            vertices = [int(x) - 1 for x in cycle.split(",")]
            for a, b in zip(vertices, vertices[1:] + vertices[:1]):
                perm[a] = b
        generators.append(perm)
    identity = tuple(range(13))
    group = {identity}
    queue = [identity]
    while queue:
        elem = queue.pop()
        for gen in generators:
            image = tuple(gen[elem[i]] for i in range(13))
            if image not in group:
                group.add(image)
                queue.append(image)
    for perm in group:
        assert {frozenset(perm[i] for i in line) for line in lines} == set(lines)
    return group


def row(terms):
    result = [0] * 13
    for vertex, coefficient in terms:
        result[vertex] += coefficient
    return result


def configurations(lines):
    index = {line: i for i, line in enumerate(lines)}
    diagonal, grids = {}, {}
    for triple in combinations(lines, 3):
        a, b, c = triple
        union = a | b | c
        if len(union) == 6 and len(a & b) == len(a & c) == len(b & c) == 1 and not a & b & c:
            tip = [next(iter(triple[i] - triple[(i+1) % 3] - triple[(i+2) % 3])) for i in range(3)]
            equations = [row([(tip[i], 1), (tip[j], 1), (next(iter(triple[i] & triple[j])), -2)])
                         for i, j in combinations(range(3), 2)]
            diagonal[tuple(sorted(index[z] for z in triple))] = equations
        if len(union) != 9:
            continue
        transversals = [z for z in lines if all(len(line & z) == 1 for line in triple)]
        for columns in combinations(transversals, 3):
            if len(frozenset.union(*columns)) != 9:
                continue
            grid = [[next(iter(line & z)) for z in columns] for line in triple]
            equations = [row([(grid[0][0], 1), (grid[i][j], 1),
                              (grid[i][0], -1), (grid[0][j], -1)])
                         for i in (1, 2) for j in (1, 2)]
            grids[tuple(sorted(index[z] for z in triple+columns))] = equations
    assert len(diagonal) == 260 and len(grids) == 13
    return diagonal | grids


def write_patterns(raw, work):
    for typ, record in enumerate(raw.decode().split("allTDesignLambdas")[1:], 1):
        blocks = re.search(r"blocks := (.*?)isBinary", record, re.S)[1]
        lines = [frozenset(int(x) - 1 for x in t)
                 for t in re.findall(r"\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]", blocks)]
        index = {line: i for i, line in enumerate(lines)}
        assert len(index) == 26 and len({p for line in lines for p in combinations(sorted(line), 2)}) == 78
        group = automorphisms(record, lines)
        assert len(group) == (39, 6)[typ-1]
        configs = configurations(lines)
        labels = {k: i for i, k in enumerate(configs)}
        masks = [sum(1 << j for j in k) for k in configs]
        actions = []
        for g in group:
            line_action = [index[frozenset(g[x] for x in line)] for line in lines]
            actions.append([labels[tuple(sorted(line_action[j] for j in k))] for k in configs])
        size = len(configs)
        seen = bytearray(size**3)
        def encode(t):
            return (t[0]*size + t[1])*size + t[2]
        total = 0
        with (work/f"patterns{typ}.txt").open("w") as out:
            for line in lines:
                print(*sorted(line), file=out)
            for equations in configs.values():
                print(len(equations), file=out)
                for equation in equations:
                    print(*equation, file=out)
            for a, b in combinations(range(260), 2):
                if masks[a] & masks[b]:
                    continue
                used = masks[a] | masks[b]
                for c in range(b+1, size):
                    if used & masks[c] or seen[encode((a, b, c))]:
                        continue
                    for g in actions:
                        seen[encode(sorted((g[a], g[b], g[c])))] = 1
                    print(a, b, c, file=out)
                    total += 1
        assert total == (25374, 164938)[typ-1]
        print(f"System {typ}: {total} configuration triples", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="read the published DESIGN file locally")
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    raw = args.input.read_bytes() if args.input else urlopen(URL, timeout=30).read()
    assert sha256(raw).hexdigest() == DIGEST
    args.work_dir.mkdir(exist_ok=True, parents=True)
    write_patterns(raw, args.work_dir)
