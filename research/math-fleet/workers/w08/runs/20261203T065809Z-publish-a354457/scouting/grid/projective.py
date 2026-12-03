import itertools
import json
import math
import re
from pathlib import Path

def square(v):
    return v >= 0 and math.isqrt(v) ** 2 == v

def shift_grids():
    grids = []
    for m in re.finditer(r'^\s*(\d+) ([0-9,]+) \| ([0-9,]+) \| (\d+),(\d+)\s*$', Path('notes.txt').read_text(), re.M):
        i, a, b, row, col = m.groups()
        rows = list(map(int, a.split(',')))
        cols = list(map(int, b.split(',')))
        defects = [(r+1, c+1) for r, x in enumerate(rows) for c, y in enumerate(cols) if not square(x+y)]
        assert defects == [(int(row), int(col))]
        grids.append((f'near-{int(i):02d}', rows, cols))
    assert len(grids) == 55
    source = Path('egense.html').read_text()
    seen = set()
    for a, b in re.findall(r'<tr><td>\[([0-9, ]+)\]</td><td>\[([0-9, ]+)\]</td>', source):
        roots1 = tuple(map(int, a.split(',')))
        roots2 = tuple(map(int, b.split(',')))
        if len(roots1) != 4 or len(roots2) != 6 or (roots1, roots2) in seen:
            continue
        seen.add((roots1, roots2))
        assert roots1[0] == roots2[0]
        rows = [v*v-roots1[0]**2 for v in roots1]
        cols = [v*v for v in roots2]
        assert all(square(a+b) for a in rows for b in cols)
        grids.append((f'egense-{len(seen):02d}', rows, cols))
    return grids

def partitions(n):
    universe = range(n)
    for s in itertools.combinations(universe, 10):
        for k in range(5):
            v = s[k:]+s[:k]
            yield False, v[:5], v[5:]
    for s in itertools.combinations(universe, 9):
        for k in range(9):
            v = s[k:]+s[:k]
            yield True, v[:5], (v[0],)+v[5:]

def analyze(grid):
    name, rows, cols = grid
    values = sorted(set(rows) | {-b for b in cols})
    homogeneous = [(v,1) for v in values] + [(1,0)]
    inf = len(values)
    di = [[x*v-u*y for u,v in homogeneous] for x,y in homogeneous]
    checked = {}
    passed = {}
    survivors = []
    def category(overlap,a,b):
        return ('shared_' if overlap else 'disjoint_') + ('with_infinity' if inf in a or inf in b else 'finite')
    for overlap,a,b in partitions(inf+1):
        key = category(overlap,a,b)
        checked[key] = checked.get(key,0)+1
        # Products equal their corresponding cross ratios times a rational square.
        if all(square(di[i][j]*di[k][l]*di[i][l]*di[k][j]) for i,k in itertools.combinations(a,2) for j,l in itertools.combinations(b,2)):
            passed[key] = passed.get(key,0)+1
            survivors.append([list(a),list(b)])
    return {'id':name,'signed_labels':values+['infinity'],'tested':checked,'passed_cross_ratios':passed,'passing_partitions':survivors}

if __name__ == '__main__':
    out = [analyze(g) for g in shift_grids()]
    Path('projective-grids.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    for label in ['near','egense']:
        group=[g for g in out if g['id'].startswith(label)]
        print(label,len(group))
        for k in ['tested','passed_cross_ratios']:
            print(k,{a:sum(g[k].get(a,0) for g in group) for a in sorted(set().union(*(g[k] for g in group)))})
