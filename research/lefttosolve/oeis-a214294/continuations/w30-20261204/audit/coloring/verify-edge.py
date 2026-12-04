"""Check the universal edge inequality on every unsymmetrized placement."""
import json
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path


def footprint(t):
    r, c, a, b = t
    assert 0 <= r <= 30 and 0 <= c <= 30 and a in (0, 2) and b in (0, 2)
    return {(r+a, c+j) for j in range(3)} | {(r+i, c+b) for i in range(3)}


def check(path):
    raw = path.read_bytes()
    cert = json.loads(raw)
    weights = {(r,c): w for r,c,w in cert['cell_weights']}
    assert len(weights) == len(cert['cell_weights']) == 85
    assert all(0 <= r <= 3 and 0 <= c <= 32 for r,c in weights)
    prices = Counter()
    budget = 0
    for positive, clique in cert['cliques']:
        assert isinstance(positive,int) and positive > 0
        ts = list(map(tuple,clique))
        assert len(ts) == len(set(ts))
        assert all(footprint(x) & footprint(y) for x,y in combinations(ts,2))
        budget += positive
        for t in ts:
            prices[t] += positive
    assert len(cert['cliques']) == 37 and budget == 178
    slacks = []
    for t in product(range(31),range(31),(0,2),(0,2)):
        value = sum(weights.get(cell,0) for cell in footprint(t))
        slacks.append(prices[t] - value)
    assert len(slacks) == 3844 and min(slacks) >= 0
    bound = sum(weights.values()) - budget
    assert bound == cert['hole_lower_bound'] == -317
    holes = set(map(tuple, cert['fixed_holes']))
    assert {(r,c) for r,c in holes if r<=3} == {(0,30),(0,32),(2,3),(3,0)}
    score = sum(weights.get(h,0) for h in holes)
    assert score == cert['fixed_score'] == -320 < bound
    print(json.dumps(dict(sha256=sha256(raw).hexdigest(), placements=len(slacks),
             cliques=len(cert['cliques']), multiplier_sum=budget, nonzero_cells=len(weights),
             minimum_tile_slack=min(slacks), board_score=sum(weights.values()),
             hole_lower_bound=bound, candidate_score=score),sort_keys=True))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('edge',type=Path)
    check(p.parse_args().edge)
