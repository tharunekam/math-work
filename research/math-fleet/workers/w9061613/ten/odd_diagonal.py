"""Eliminate the diagonally opposed triple corners on odd ten-hole boards (n>=50)."""
from collections import defaultdict
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "nine"))
from corner_pairs import Corner
from shallow_frontiers import Strip
from signed_profiles import signature, normalize, oriented


def goal(n):
    board = [(n % 2) * ((n + 2 - i) // 3) for i in range(3)]
    tiles, rem = divmod(n*n-10, 5)
    assert rem == 0
    return (board[0]-board[2], board[1]-board[2], board[0]-board[2],
            board[1]-board[2], board[2]-tiles, board[2]-tiles)


def subtract(a, b):
    return tuple(x-y for x, y in zip(a, b))


def endpoints(triples, pairs):
    strip = Strip(5)
    right = [strip.prefix(p, 13) for p in pairs]
    series = {}
    for triple in triples:
        for pts in (triple, [(y,x) for x,y in triple]):
            key = tuple(sorted((x,y) for x,y in pts if y<5))
            if key in series:
                continue
            state = strip.prefix(key, 15)
            seen, flags = {}, []
            width = 30
            while True:
                snapshot = (width%6, frozenset(state))
                if snapshot in seen:
                    series[key] = (seen[snapshot], width, flags)
                    break
                seen[snapshot] = width
                flags.append([strip.join(state, r) for r in right])
                state = strip.next(state, 0)
                width += 1
    assert max(row[0] for row in series.values()) == 41
    assert all(stop-start == 6 for start,stop,_ in series.values())
    return series


def usable(series, points, n):
    key = tuple(sorted((x,y) for x,y in points if y<5))
    first, stop, flags = series[key]
    index = n if n<stop else first+(n-first)%(stop-first)
    return flags[index-30]


def surviving(n, series, triples, pairs):
    out = []
    before = 0
    for ne in range(4):
        for sw in range(4):
            rhs = defaultdict(list)
            northwest = []
            southeast = []
            fixed = oriented(n,1,pairs[ne]) + oriented(n,2,pairs[sw])
            for j, points in enumerate(triples):
                vertical = usable(series, points, n)
                horizontal = usable(series, [(y,x) for x,y in points], n)
                if vertical[sw] and horizontal[ne ^ 1]:
                    northwest.append(j)
                if vertical[ne] and horizontal[sw ^ 1]:
                    southeast.append(j)
                    rhs[normalize(signature(oriented(n,3,points)))].append(j)
            before += len(northwest)*len(southeast)
            target = subtract(goal(n), signature(fixed))
            for j in northwest:
                needed = normalize(subtract(target, signature(triples[j])))
                out.extend((j,ne,sw,k) for k in rhs.get(needed, []))
    return before, sorted(out)


def main():
    nine = HERE.parent / "nine"
    pairs = json.loads((nine / "corner-classification.json").read_text())["fifteen_feasible_pairs"]
    triples = json.loads((nine / "triple-classification.json").read_text())["triples"]
    series = endpoints(triples, pairs)
    witnesses = set()
    for n in (55,65,75):
        before, candidates = surviving(n,series,triples,pairs)
        print(n, before, candidates)
        for nw, _, _, se in candidates:
            witnesses.update((nw,se))
    assert witnesses == {87,146}
    model = Corner(22)
    for idx in sorted(witnesses):
        assert not model.admits(tuple(map(tuple,triples[idx])))
    print("depth 22 rejected both triples", model.nodes)
    assert model.nodes == 14414


if __name__ == "__main__":
    main()
