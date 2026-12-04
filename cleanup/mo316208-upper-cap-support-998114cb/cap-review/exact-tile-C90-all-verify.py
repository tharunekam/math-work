"""Replay every finite degree-cover proof against an independently generated tile catalogue."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / 'exact-tile-C90-check.py'))


def slots(quarter):
    raw = frozenset((side, u) for side in (0, 1) for u in range(100)
                    if all((90 - edge[side] - u) % 8 != 0 or 90 - edge[side] > u
                           for edge in base['Q']))
    fixed = {(side, edge[side]) for side in (0, 1) for edge in (*base['CORE'], *quarter)}
    return raw - fixed - {(0, 10)}


def quarters():
    open_slots = slots(())
    quartets = set()
    for double_mid in range(1, 199, 2):
        differences = [double_mid - 2 * a for a in range(0, 100, 2)
                       if (0, a) in open_slots and (1, double_mid - a) in open_slots]
        for ds in combinations(differences, 4):
            if sum(Fraction(1, d) for d in ds) == 0:
                quartets.add(tuple(sorted(((double_mid-d)//2,(double_mid+d)//2) for d in ds)))
    return quartets


def row_slots(row):
    tag, p, k = row
    return frozenset((side, p + (2*side-1)*k*d) for d in base['SHAPES'][tag] for side in (0, 1))


def replay(result, names):
    quarter = tuple(map(tuple, result['quartet']))
    initial = slots(quarter)
    it = iter(result['trace'])
    def visit(remaining):
        slot, recorded = next(it)
        side, u = slot
        assert (side, u) in remaining
        candidates = {(tag, u + (1-2*side)*k*d, k)
                      for tag in names for k in range(-8, 9) if k for d in base['SHAPES'][tag]}
        exact = {row for row in candidates if row_slots(row) <= remaining}
        listed = list(map(tuple,recorded))
        assert set(listed) == exact and len(listed) == len(exact)
        for row in listed:
            visit(remaining - row_slots(row))
    visit(initial)
    assert next(it, None) is None and len(result['trace']) == result['nodes']
    assert result['status'] == 'contradiction'
    return quarter


if __name__ == '__main__':
    all_quarters = quarters()
    assert len(all_quarters) == 67
    original = json.loads((HERE/'exact-tile-C90-all.json').read_text())
    expanded = json.loads((HERE/'exact-tile-C90-all-K.json').read_text())
    for shapes, cases in [('TGH',original['all_TGH_quartets']),('TGHK',expanded['cases'])]:
        assert len(cases) == 67 and {replay(c,shapes) for c in cases} == all_quarters
        nodes = Counter(c['nodes'] for c in cases)
        print(shapes, sum(c['nodes'] for c in cases), 'nodes. Histogram', dict(sorted(nodes.items())))
    replay(original['fixed_S47_TGHK'], 'TGHK')
    print('All 134 proofs and the separate six-node S47 proof replayed.')
