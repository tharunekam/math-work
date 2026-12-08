"""Exact branching proof for the fourteen-diameter-endpoint part of order 17."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd
import sys

from verify import analyse, covering_graphs

MONOMIALS = list(combinations_with_replacement(range(8), 3))
COLUMNS = {t: i for i, t in enumerate(MONOMIALS)}


@lru_cache(maxsize=None)
def gram_row(ranks):
    a, b, c, ab, ac, bc = ranks

    def linear(i, j, k):
        return [int(t < i) + int(t < j) - int(t < k) for t in range(8)]

    x, y, z = linear(a,a,0), linear(b,b,0), linear(c,c,0)
    xy, xz, yz = linear(a,b,ab), linear(a,c,ac), linear(b,c,bc)
    row = [0] * len(MONOMIALS)
    for i in range(8):
        for j in range(8):
            for k in range(8):
                coeff = (x[i]*y[j]*z[k] + 2*xy[i]*xz[j]*yz[k]
                         - x[i]*yz[j]*yz[k] - y[i]*xz[j]*xz[k] - z[i]*xy[j]*xy[k])
                row[COLUMNS[tuple(sorted((i, j, k)))]] += coeff
    return tuple(row)


def one_sign(row):
    return (min(row) >= 0 or max(row) <= 0) and any(row)


def impossible(rows):
    data = []
    for row in rows:
        if one_sign(row):
            return True
        if any(row):
            data.append(list(row))
    lead = 0
    for column in range(len(MONOMIALS)):
        pivot = next((i for i in range(lead, len(data)) if data[i][column]), None)
        if pivot is None:
            continue
        data[lead], data[pivot] = data[pivot], data[lead]
        base = data[lead]
        for i, row in enumerate(data):
            if i == lead or not row[column]:
                continue
            a, b = row[column], base[column]
            den = gcd(a, b)
            new = [(b//den)*v - (a//den)*w for v, w in zip(row, base)]
            if one_sign(new):
                return True
            div = gcd(*new)
            data[i] = [v//div for v in new] if div > 1 else new
        lead += 1
        if lead == len(data):
            break
    return False


def close(m, pairs, graph):
    index = {e: i for i, e in enumerate(pairs)}

    def pid(a, b):
        return index[tuple(sorted((a, b)))]

    quads = [tuple(pid(i,j) for i,j in combinations(q, 2)) for q in combinations(range(m), 4)]
    stats = Counter()

    def visit(parent):
        result = analyse(m, pairs, graph, domains=parent, strong=True)
        if isinstance(result, str):
            stats[result] += 1
            return
        fixed = [next(iter(d)) if len(d) == 1 else 0 for d in result]
        patterns = dict.fromkeys(tuple(fixed[i] for i in quad) for quad in quads
                                 if all(fixed[i] for i in quad))
        if impossible(gram_row(pattern) for pattern in patterns):
            stats["gram"] += 1
            return
        choices = []
        for i, (a,b) in enumerate(pairs):
            if len(result[i]) > 1:
                score = 0
                for c in range(m):
                    if c == a or c == b:
                        continue
                    left, right = fixed[pid(a,c)], fixed[pid(b,c)]
                    score += 10 if left and right else (2 if left or right else 0)
                choices.append((len(result[i]), -score, i))
        if not choices:
            raise AssertionError(("unexcluded complete rank assignment", m, graph, fixed))
        split = min(choices)[2]
        stats["branches"] += 1
        for rank in sorted(result[split]):
            child = list(result)
            child[split] = {rank}
            visit(child)

    visit(None)
    return stats


def main():
    m = 14
    pairs, graphs, counts = covering_graphs(m)
    assert len(graphs) == 419
    start, step = map(int, sys.argv[1:]) if len(sys.argv) > 1 else (0, 1)
    assert 0 <= start < step
    chosen = sorted(graphs)[start::step]
    totals = Counter()
    for g in chosen:
        totals.update(close(m, pairs, g))
    print("order", m, "shard", start, "/", step, "graphs", len(chosen),
          "terminal and branch counts", dict(totals), flush=True)


if __name__ == "__main__":
    main()
