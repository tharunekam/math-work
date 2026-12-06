"""CNF for Erdős 107, w875: Szekeres–Peters case with 9 fixed orientations.
Adapted from W245 geometric_cnf.py (blob 58727a0856b667f26011c2dd51f5e250d494b55a)
and W93's W40Rules.Rule.clause encoding, commit 76b66dfd258c8629c4673b3772450c8239c3bfbd.
The canonical row order and variable encoding are unchanged from those independent cases.
The signed triples come from @paulogeyer's registered reduction #166922, H3.
"""
from itertools import combinations
import sys

FIXED = (
    (6, 7, 8, True),
    (7, 8, 9, True),
    (5, 6, 7, False),
    (8, 9, 10, False),
    (2, 3, 4, False),
    (11, 12, 13, False),
    (4, 5, 8, False),
    (7, 10, 11, False),
    (4, 7, 8, True),
)
VERTICES = tuple(range(16))


def instance():
    # Variable IDs are one-based. The clause key is a Lean constructor and arguments.
    variables = [("color", *v) for v in combinations(VERTICES, 3)]
    variables.extend(("auxiliary", tag, a, b) for tag in range(1, 5)
                     for a, b in combinations(VERTICES, 2))
    ids = {key: n for n, key in enumerate(variables, 1)}
    rows = []

    def col(a, b, c):
        return ids["color", a, b, c]

    def aux(tag, a, b):
        return ids["auxiliary", tag, a, b]

    def add(rule, args, clause):
        rows.append(((rule, *args), tuple(clause)))

    for points in combinations(VERTICES, 4):
        a, b, c, d = points
        ordered = (col(a, b, c), col(a, b, d), col(a, c, d), col(b, c, d))
        for slot, (x, y, z) in enumerate(combinations(ordered, 3)):
            for bit in (False, True):
                k = -1 if bit else 1
                add("packet", (*points, slot, bit), (k * x, -k * y, k * z))
    for a, b, c, d, e in combinations(VERTICES, 5):
        add("noTrue5", (a, b, c, d, e), (-col(a,b,c), -col(b,c,d), -col(c,d,e)))
    for a, b, c, d, e, f in combinations(VERTICES, 6):
        add("noFalse6", (a,b,c,d,e,f), (col(a,b,c), col(b,c,d), col(c,d,e), col(d,e,f)))
    for a, b in combinations(VERTICES, 2):
        interior = range(a + 1, b)
        add("joined44", (a, b), (-aux(3, a, b), -aux(2, a, b)))
        add("joined35", (a, b), (-aux(1, a, b), -aux(4, a, b)))
        for x in interior:
            add("end3True", (a,x,b), (-col(a,x,b), aux(1,a,b)))
        for x, y in combinations(interior, 2):
            add("end4True", (a,x,y,b), (-col(a,x,y), -col(x,y,b), aux(3,a,b)))
            add("end4False", (a,x,y,b), (col(a,x,y), col(x,y,b), aux(2,a,b)))
        for x,y,z in combinations(interior, 3):
            add("end5False", (a,x,y,z,b), (col(a,x,y), col(x,y,z), col(y,z,b), aux(4,a,b)))
    for a,b,c,bit in FIXED:
        add("unit", (a,b,c,bit), (col(a,b,c) if bit else -col(a,b,c),))
    return variables, rows


if __name__ == "__main__":
    variables, rows = instance()
    print("p cnf", len(variables), len(rows))
    for _, clause in rows:
        print(*clause, 0)
