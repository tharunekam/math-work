"""Projective cost of all choices of at most four old five-sets on six prescribed cycles."""
from itertools import combinations
from math import comb

SUPPORTS = [[39,43,53,58,60,71,75,85,90,92,102,105,108,113,114],
    [15,23,43,53,57,77,270,275,278,281,291,293,298,308,312,325,329,332],
    [15,23,43,53,57,78,269,275,278,281,291,293,298,308,312,326,330,332],
    [15,23,43,53,99,101,269,270,275,278,297,298,305,308,323,325,354,356],
    [15,23,43,53,105,113,269,270,275,278,291,293,298,308,329,337,360,368],
    [15,23,27,39,45,54,263,270,277,281,282,291,297,300,306,308]]
for index, support in enumerate(SUPPORTS):
    vertices = sorted({i for t in support for i in range(t.bit_length()) if t >> i & 1})
    rows = [sum(1 << i for i in x) for x in combinations(vertices, 4)]
    coordinate = {row: i for i, row in enumerate(rows)}
    target = sum(1 << coordinate[t] for t in support)
    boundaries = []
    cap = 0
    for face in combinations(vertices, 5):
        t = sum(1 << i for i in face)
        column = sum(1 << coordinate[t ^ (1 << i)] for i in face)
        boundaries.append(column)
        cap = max(cap, (column & target).bit_count())
    results = []
    for k in range(5):
        best = len(support) + 5*k
        count = 0
        for choice in combinations(boundaries, k):
            residual = target
            for column in choice:
                residual ^= column
            best = min(best, k + residual.bit_count())
            count += 1
        assert count == comb(len(boundaries), k)
        results.append(best)
    print(index, len(support), len(vertices), cap, *results)
