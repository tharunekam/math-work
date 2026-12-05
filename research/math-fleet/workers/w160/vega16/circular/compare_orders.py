"""Classify all fourteen-, fifteen- and sixteen-vertex induced Vega supports by circle folds."""
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from model import NEIGHBORS

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def compatible_unions(order):
    period = 3 * order - 1
    neighbors = [sum(1 << j for j in range(period) if order <= abs(j-i) <= 2*order - 1)
                 for i in range(period)]
    unions = [0] * (1 << period)
    for mask in range(1, len(unions)):
        bit = mask & -mask
        unions[mask] = unions[mask ^ bit] | neighbors[bit.bit_length()-1]
    return unions

def coloring(mask, order, unions):
    vertices = list(bits(mask))
    neighbors = {i: list(bits(NEIGHBORS[i] & mask)) for i in vertices}
    first = min(vertices, key=lambda i: (-len(neighbors[i]), i))
    period = 3*order-1
    domains = {i: (1 << period)-1 for i in vertices}
    domains[first] = 1  # translations act transitively on the circular colors
    visited = 0

    def visit(allowed):
        nonlocal visited
        visited += 1
        pending = vertices.copy()
        while pending:
            i = pending.pop()
            for j in neighbors[i]:
                new = allowed[j] & unions[allowed[i]]
                if not new:
                    return None
                if new != allowed[j]:
                    allowed[j] = new
                    pending.append(j)
        choices = [i for i in vertices if allowed[i].bit_count() > 1]
        if not choices:
            result = {i: allowed[i].bit_length()-1 for i in vertices}
            assert all(order <= abs(result[i]-result[j]) <= 2*order-1
                       for i in vertices for j in neighbors[i])
            return result
        i = min(choices, key=lambda j: (allowed[j].bit_count(), -len(neighbors[j]), j))
        for color in bits(allowed[i]):
            new = allowed.copy()
            new[i] = 1 << color
            found = visit(new)
            if found is not None:
                return found
        return None

    return visit(domains), visited

def classify():
    four, five = map(compatible_unions, (4, 5))
    rows, totals = [], {k: [0, 0] for k in (14,15,16)}
    visits = [0,0]
    for size in (14,15,16):
        for vertices in combinations(range(16), size):
            mask = sum(1 << i for i in vertices)
            small, count = coloring(mask, 4, four)
            visits[0] += count
            if small is not None:
                totals[size][0] += 1
                rows.append({"mask":mask, "order_four": [small.get(i,0) for i in range(16)]})
                continue
            bigger, count = coloring(mask, 5, five)
            visits[1] += count
            if bigger is not None:
                raise ValueError("additional order-five support " + str(mask))
            totals[size][1] += 1
            rows.append({"mask":mask, "order_five_impossible":True, "search_nodes":count})
    print(json.dumps({"by_size_four_or_impossible":totals,"nodes":visits,"supports":rows},
                     sort_keys=True, separators=(",",":")))

if __name__ == "__main__":
    classify()
