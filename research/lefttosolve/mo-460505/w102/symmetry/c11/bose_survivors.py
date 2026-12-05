"""Classify the rooted K10 survivors as quasigroups and test their generated local planes."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2] / "constructions"


def table_from_factors(encoded, root):
    labels = [v for v in range(10) if v != root]
    rename = {x:i for i,x in enumerate(labels)}
    table = [[i if i == j else -1 for j in range(9)] for i in range(9)]
    for match in encoded.split():
        pairs = [(int(match[i]), int(match[i+1])) for i in range(0,10,2)]
        c, = [b if a == root else a for a,b in pairs if root in (a,b)]
        for a,b in pairs:
            if root not in (a,b):
                i,j = rename[a],rename[b]
                table[i][j] = table[j][i] = rename[c]
    return table


def canonical(table):
    """Try every generating pair, or every generating triple if a pair is insufficient."""
    for size in (2,3,4):
        representatives = []
        for seed in permutations(range(9),size):
            ordered = list(seed)
            j = 0
            while j < len(ordered):
                for i in range(j):
                    new = table[ordered[i]][ordered[j]]
                    if new not in ordered:
                        ordered.append(new)
                j += 1
            if len(ordered) == 9:
                put = {x:i for i,x in enumerate(ordered)}
                representatives.append(tuple(put[table[a][b]] for a in ordered for b in ordered))
        if representatives:
            best = min(representatives)
            return best, representatives.count(best), size
    raise ValueError("all four row generators failed")


def cycle_type(table):
    out = []
    for row in table:
        unseen = set(range(9))
        sizes = []
        while unseen:
            i = min(unseen)
            path = []
            while i in unseen:
                unseen.remove(i)
                path.append(i)
                i = row[i]
            sizes.append(len(path))
        out.append(tuple(sorted(sizes)))
    return sorted(out)


def plane_table(table):
    join = [[i if i == j else None for j in range(27)] for i in range(27)]
    for i in range(9):
        for a,b in combinations(range(3),2):
            join[3*i+a][3*i+b] = join[3*i+b][3*i+a] = 3*i+3-a-b
    for a,b in combinations(range(9),2):
        c = table[a][b]
        for t in range(3):
            L = 3*a+t,3*b+t,3*c+(t+1)%3
            for i,j in combinations(range(3),2):
                join[L[i]][L[j]] = join[L[j]][L[i]] = L[3-i-j]
    return join


def hull_histogram(table):
    join = plane_table(table)
    hist = Counter()
    for seed in combinations(range(27),3):
        ordered, seen = list(seed), set(seed)
        j = 0
        while j < len(ordered):
            for i in range(j):
                z = join[ordered[i]][ordered[j]]
                if z not in seen:
                    seen.add(z)
                    ordered.append(z)
            j += 1
        hist[len(ordered)] += 1
    return dict(sorted(hist.items()))


def main():
    rows = (ROOT/"k10-factorizations.txt").read_text().splitlines()
    tests = json.loads((ROOT/"all-bose-result.json").read_text())["survivors"]
    groups = {}
    emit_joins = sys.argv[1:] == ["--joins"]
    for factor, root in tests:
        table = table_from_factors(rows[factor],root)
        key, aut, size = canonical(table)
        if key not in groups:
            if emit_joins:
                print(factor, *(x for row in plane_table(table) for x in row))
            cyc = cycle_type(table)
            groups[key] = dict(roots=[], automorphisms=aut, generators=size,
                               cycles_8=cyc.count((1,8)), cycles_4_4=cyc.count((1,4,4)),
                               local_hulls=hull_histogram(table))
        groups[key]["roots"].append([factor,root])
    out = {"rooted_survivors":len(tests), "quasigroup_classes":len(groups),
           "classes":list(groups.values())}
    if not emit_joins:
        print(json.dumps(out,indent=2))


if __name__ == "__main__":
    main()
