"""Verify all potential inequalities directly from the local truth table."""
import json
from pathlib import Path


def next_state(s, center, exterior):
    cells = [center] + [(s >> i) & 1 for i in range(9)] + [exterior]
    result = 0
    for i in range(9):
        label = 4 * cells[i] + 2 * cells[i + 1] + cells[i + 2]
        result |= ((30 >> label) & 1) << i
    return result


def verify(entry):
    gap, sign, price = (entry[k] for k in ('gap', 'sign', 'price'))
    ranks = [[int(digit, 16) for digit in row] for row in entry['rows']]
    assert len(ranks) == gap and all(len(row) == 512 for row in ranks)
    assert max(ranks[-1]) == entry['cap'] and min(map(min, ranks)) >= 0
    minimum = None
    for h, row in enumerate(ranks):
        for s, old in enumerate(row):
            best = 0
            for b in [0, 1]:
                h1 = 0 if b else min(h+1, gap-1)
                div = price if b and h < gap-1 else 0
                for e in [0, 1]:
                    gain = sign * (((s >> 1) & 1) - 2*b) - div
                    credit = gain + ranks[h1][next_state(s,b,e)]
                    slack = old - credit
                    assert slack >= 0, (gap,h,s,b,e)
                    minimum = slack if minimum is None else min(minimum, slack)
                    best = max(best, credit)
            assert best == old, (h,s,old,best)
    return {'gap':gap,'sign':sign,'price':price,'initial_cap':max(ranks[-1]),'minimum_slack':minimum,'checked':4*512*gap}

if __name__ == '__main__':
    certificate = json.loads(Path(__file__).with_name('gap-potentials.json').read_text())
    print(json.dumps([verify(e) for e in certificate['potentials']], indent=2))
