"""Necessary matching capacities in a coloring with maximum-degree palette."""
from functools import lru_cache
from pathlib import Path
import json, sys

def classify(masks, k):
    pairs = [(1 << i) | (1 << j) for i in range(13) for j in range(i)
             if all((((1 << i) | (1 << j)) & m) != ((1 << i) | (1 << j)) for m in masks)]
    degree = [sum(bool(m >> i & 1) for m in masks+pairs) for i in range(13)]
    tight = sum(1 << i for i,d in enumerate(degree) if d == k)
    ordinary = set(pairs)
    @lru_cache(None)
    def match(free):
        if not free:
            return 0
        x = free & -free
        rest = free ^ x
        best = -999 if x & tight else match(rest)
        possible = rest
        while possible:
            y = possible & -possible
            possible ^= y
            if (x|y) in ordinary:
                best = max(best, 1+match(rest^y))
        return best
    compatible, capacities = {}, {}
    for selected in range(1 << len(masks)):
        whole = 0
        for i,m in enumerate(masks):
            if selected >> i & 1:
                if whole & m:
                    break
                whole |= m
        else:
            val = match(8191 ^ whole)
            if val >= 0:
                capacities[selected] = val
    for i in range(len(masks)):
        compatible[1<<i] = [s for s in capacities if s >> i & 1]
    @lru_cache(None)
    def best(rest, count):
        if not rest:
            return count * capacities.get(0,-999)
        if not count:
            return -999
        return max((capacities[s]+best(rest ^ s,count-1)
                    for s in compatible[rest & -rest] if s & rest == s),default=-999)
    upper = best((1 << len(masks))-1, k)
    return {'masks':masks,'k':k,'tight_mask':tight,'ordinary_lines':len(pairs),
            'valid_large_classes':len(capacities),'maximum_ordinary_capacity':upper}

if __name__ == '__main__':
    rows = [classify(list(map(int,s.split(','))), 10)
            for s in Path(sys.argv[1]).read_text().splitlines()]
    print(json.dumps(rows,separators=(',',':')))
