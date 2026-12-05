"""Projective cost of all choices of at most five old five-sets on fifteen nineteen-facet cycles."""
from itertools import combinations
from math import comb

SUPPORTS = [[15,23,27,39,45,54,71,270,277,281,282,291,297,300,306,308,323,325,326],
    [15,23,27,39,45,54,78,263,277,281,282,291,297,300,306,308,326,330,332],
    [15,23,27,45,54,60,89,270,277,282,284,293,294,297,306,312,329,337,344],
    [15,23,27,39,45,54,89,263,270,277,282,291,297,300,306,308,329,337,344],
    [15,23,27,45,54,60,105,270,277,281,282,284,293,294,306,312,329,353,360],
    [15,23,27,39,45,71,78,277,278,281,282,291,294,297,300,323,325,330,332],
    [15,23,43,53,57,77,89,270,275,278,291,293,298,308,312,325,332,337,344],
    [15,23,27,45,54,101,102,270,277,281,282,297,300,306,308,325,326,353,354],
    [15,23,27,45,78,101,102,277,278,281,282,294,297,300,325,330,332,353,354],
    [15,23,27,45,85,105,113,270,278,281,282,293,300,305,325,329,340,360,368],
    [15,23,27,39,45,86,102,263,270,277,281,282,291,297,300,338,340,354,356],
    [15,23,43,51,77,86,92,270,277,284,297,298,305,306,325,326,329,338,344],
    [15,23,43,51,77,89,113,270,277,278,281,297,298,306,325,332,344,353,368],
    [15,23,27,45,86,101,116,270,277,281,282,297,300,308,325,326,338,353,368],
    [15,23,27,39,45,58,60,263,270,277,278,281,284,291,294,297,298,306,308]]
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
    for k in range(6):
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
