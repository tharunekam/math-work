"""Exhaust actual adjacent and diagonal pairs of three-hole corners; no loose cell."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json

from odd_diagonal import goal, normalize, oriented, signature, subtract
from one_loose import Series, Strip, turn


def run(n, triples, pairs):
    all_shapes = triples + pairs
    def short(points):
        return tuple(sorted((x,y) for x,y in points if y<5))
    ids = [(short(q),short(turn(q))) for q in all_shapes]
    distinct = set(k for row in ids for k in row)
    strip = Strip(5)
    series = {k: Series(strip,k,15) for k in distinct}
    # The far endpoint must process all fifteen columns when it is triple.
    # The seam has two columns, so the near prefix is of length n-17.
    assert max(s.start for s in series.values()) + 17 == 43
    left = {k:v.at(n-17) for k,v in series.items()}
    right = {k:v.at(15) for k,v in series.items()}
    flags = {(a,b): strip.join(left[a],right[b]) for a in distinct for b in distinct}
    def edge(i,j,orientation):
        return flags[ids[i][orientation],ids[j][orientation]]
    sig = [[signature(oriented(n,k,q)) for k in range(4)] for q in all_shapes]
    results = []
    for b in (3,1):
        fixed = [k for k in range(4) if k not in (0,b)]
        second = defaultdict(list)
        for i in range(len(triples)):
            second[normalize(sig[i][b])].append(i)
        survivors = []
        before = 0
        for x,y in product(range(4),repeat=2):
            board = [0]*4
            board[fixed[0]], board[fixed[1]] = len(triples)+x,len(triples)+y
            need = subtract(subtract(goal(n),sig[board[fixed[0]]][fixed[0]]),
                            sig[board[fixed[1]]][fixed[1]])
            for i in range(len(triples)):
                board[0]=i
                for j in second[normalize(subtract(need,sig[i][0]))]:
                    board[b]=j
                    before += 1
                    nw,ne,sw,se = board
                    if (edge(nw,ne,1) and edge(nw,sw,0) and
                            edge(sw,se,1) and edge(ne,se,0)):
                        survivors.append([i,j,x,y])
        results.append({"second_corner": b,"after_signed": before,"survivors": survivors})
    return results


def main():
    nine = Path(__file__).resolve().parents[1] / "nine"
    triples = json.loads((nine/"triple-classification.json").read_text())["triples"]
    pairs = json.loads((nine/"corner-classification.json").read_text())["fifteen_feasible_pairs"]
    for n in (50,60,70):
        results = run(n,triples,pairs)
        print(n,[(r["after_signed"],len(r["survivors"])) for r in results])
        if n%6:
            assert not any(row["survivors"] for row in results)
        else:
            assert [len(row["survivors"]) for row in results] == [724,550]
        print(json.dumps(results,separators=(",",":")))


if __name__ == "__main__":
    main()
