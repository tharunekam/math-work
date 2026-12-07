"""Search for stronger perturbations; all reported witnesses receive pure-integer checks."""
from contextlib import redirect_stdout
from itertools import combinations
from os import devnull
from pathlib import Path
import runpy

with open(devnull, 'w') as sink, redirect_stdout(sink):
    base = runpy.run_path(str(Path(__file__).with_name('verify.py')))
selected, layers = base['selected'], base['layers']
kept = {(i, v) for i, layer in enumerate(selected) for v in layer}
faces = [frozenset([(i, v), (i, v ^ (1 << k)), (k, v), (k, v ^ (1 << i))])
         for i, k in combinations(range(6), 2) for v in set(layers[i]) & set(layers[k])]

def improve(active):
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    free = [(i, v) for i in active for v in layers[i]]
    index = {z: t for t, z in enumerate(free)}
    fixed = kept - set(free)
    rows, caps = [], []
    for face in faces:
        row = np.zeros(len(free), dtype='int8')
        for z in face & index.keys():
            row[index[z]] = 1
        cap = 3 - len(face & fixed)
        if row.sum() > cap:
            rows.append(row)
            caps.append(cap)
    n = len(free)
    opt = milp(-np.ones(n), integrality=np.ones(n), bounds=Bounds(0,1),
               constraints=LinearConstraint(rows, -np.inf, caps),
               options={'time_limit':60, 'mip_rel_gap':0.0})
    assert opt.x is not None
    other = {z for z, score in zip(free, opt.x) if score > 0.5} | fixed
    assert all(not f <= other for f in faces)
    return opt.success, len(other), sorted(kept-other), sorted(other-kept)

if __name__ == '__main__':
    for active in combinations(range(6), 2):
        ok, edges, rem, add = improve(active)
        print(active, ok, edges, flush=True)
        if edges > len(kept):
            print('Remove', rem, 'Add', add, flush=True)
