"""Reconstruct the bare rooted Bose fragment and check its three-plane obstruction."""
from itertools import combinations
from pathlib import Path
import argparse
import json
import runpy

ROOT = Path(__file__).resolve().parent
geom = runpy.run_path(str(ROOT / 'sample-227-stabilizer.py'))
add = geom['sum_label']


def neg(x):
    return add(x, x)


def diff(x, y):
    return add(x, neg(y))


def join(table, x, y):
    assert x != y
    d = diff(x, y)
    if d in table:
        return diff(table[d], add(x, y))
    return None


def nonlinear(table, points):
    assert len(set(points)) == len(points) == 3
    for x, y in combinations(points, 2):
        z = join(table, x, y)
        if z is not None and z not in points:
            return [x, y, z]
    raise AssertionError(('noncollinearity unproved', points))


def hull(table, seed, limit=28):
    points = sorted(set(seed))
    trace = []
    while len(points) < limit:
        for x, y in combinations(points, 2):
            z = join(table, x, y)
            if z is not None and z not in points:
                points.append(z)
                trace.append([x, y, z])
                break
        else:
            break
    return {'points': points, 'joins': trace}


def verify(folder):
    _, table = geom['read_case'](folder)
    assert len(table) == 218 and 980 not in table and neg(980) not in table
    seeds = [[0,120,729], [1823,1860,1741], [768,851,1092]]
    nonlinear_seeds = [nonlinear(table, s) for s in seeds]
    fragments = [hull(table, s) for s in seeds]
    X, Y, Z = [set(f['points']) for f in fragments]
    common = sorted(X & Y)
    assert common == [120,1298,1860]
    union = hull(table, X | Y)
    link = [1860,1741,768]
    assert set(link) <= Z & set(union['points'])
    nonlinear_link = nonlinear(table, link)
    glued = hull(table, Z | set(union['points']))
    assert len(glued['points']) >= 28
    defect = add(common[0], add(*common[1:]))
    assert defect == 2 and table[2] == table[1] == 0
    new = set()
    for x, y in combinations(common, 2):
        for a, b in [(x,y),(y,x)]:
            d = diff(a, b)
            assert d not in table
            new.add(d)
    inferred = dict(table)
    for d in new: inferred[d] = defect
    small_seed = [0,1,1293]
    small_nc = nonlinear(inferred, small_seed)
    small = hull(inferred, small_seed)
    S = set(small['points'])
    assert len(S) == 9
    pairs = [[x,y,join(inferred,x,y)] for x,y in combinations(sorted(S),2)]
    assert len(pairs) == 36 and all(z in S for _,_,z in pairs)
    return dict(sample=227, prescribed_signed_directions=len(table), host_assignments=0,
                seeds=seeds, noncollinearity_witnesses=nonlinear_seeds, fragments=fragments,
                common=common, equal_planes_union=union, link=link, link_nonlinearity=nonlinear_link,
                equal_planes_glued=glued, forced_signed_directions=sorted(new), forced_defect=defect,
                nine_seed=small_seed, nine_seed_nonlinearity=small_nc, nine_hull=small, all_nine_pairs=pairs)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,default=ROOT)
    p.add_argument('--receipt',type=Path)
    args=p.parse_args()
    result=verify(args.inputs)
    body=json.dumps(result,indent=2)+'\n'
    if args.receipt: args.receipt.write_text(body)
    else: print(body,end='')
