"""Exact base expansion enumeration for the retained Q5 direction-zero lift."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import platform


def main():
    p = Path(__file__).resolve().parent / 'joint-flow-milp-q5-positive-Q0.json'
    data = json.loads(p.read_bytes())
    edges = {tuple(sorted(e)) for e in data['edges']}
    sites = range(16)
    chosen = {x for x in sites if (2*x, 2*x+1) in edges}
    omitted = set(sites) - chosen
    common = {(x, y) for x, y in combinations(sites, 2) if (x ^ y).bit_count() == 1
              and (2*x, 2*y) in edges and (2*x+1, 2*y+1) in edges}
    assert len(common) == 12
    assert all((x in chosen) != (y in chosen) for x, y in common)
    nbrs = {x:{y for y in chosen if tuple(sorted((x, y))) in common} for x in omitted}
    rows = []
    minima = {}
    for t in range(1, len(omitted)+1):
        vals = []
        for subset in combinations(sorted(omitted), t):
            neighbors = set.union(*(nbrs[x] for x in subset))
            ratio = Fraction(len(neighbors), t)
            assert ratio > 1
            vals.append(ratio)
            rows.append({'sites':subset,'neighbors':sorted(neighbors),'ratio':str(ratio)})
        minima[t] = str(min(vals))
    assert minima == {1:'2',2:'3/2',3:'5/3',4:'7/4',5:'2'}
    print(json.dumps({'status':'PASS','exit_status':0,'python_version':platform.python_version(),
        'command':'python3 w33-research/geodesics/check_product_base_hall.py',
        'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'input_sha256':sha256(p.read_bytes()).hexdigest(),'selected':sorted(chosen),
        'omitted':sorted(omitted),'common_edges':sorted(common),'minimum_ratios':minima,
        'subsets':rows},indent=2))


if __name__ == '__main__':
    main()
