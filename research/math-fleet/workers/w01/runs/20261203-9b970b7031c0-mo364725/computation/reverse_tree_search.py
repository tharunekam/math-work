"""Search for integral two-tree obstructions in cores of integral three-trees.

Walk through certified unimodular basis swaps in the full simplex boundary,
then delete free triangle/tetrahedron pairs in random order. The remaining
complex is integral-acyclic. A full-column unit minor of its top boundary
certifies an integral two-tree among the remaining triangles.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import json
import random

import numpy as np


def boundary_tables(m):
    triangles = list(combinations(range(m), 3))
    indices = {f: i for i, f in enumerate(triangles)}
    tetrahedra = list(combinations(range(m), 4))
    facets = [[indices[t[:k] + t[k+1:]] for k in range(4)] for t in tetrahedra]
    coords = {f: i for i, f in enumerate(f for f in triangles if 0 not in f)}
    mat = np.zeros((len(coords), len(tetrahedra)), dtype=np.int64)
    for j, t in enumerate(tetrahedra):
        for k in range(4):
            tri = t[:k] + t[k+1:]
            if tri in coords:
                mat[coords[tri], j] = (-1)**k
    base = [i for i, t in enumerate(tetrahedra) if t[0] == 0]
    assert np.array_equal(mat[:, base], np.eye(len(base), dtype=int))
    return facets, mat, base


def collapsed_core(base, facets, rng):
    incident = defaultdict(set)
    for t in base:
        for f in facets[t]:
            incident[f].add(t)
    free = [f for f, cells in incident.items() if len(cells) == 1]
    rng.shuffle(free)
    core = set(base)
    removed_triangles = []
    while free:
        idx = rng.randrange(len(free))
        free[idx], free[-1] = free[-1], free[idx]
        f = free.pop()
        if len(incident[f]) != 1:
            continue
        t = next(iter(incident[f]))
        core.remove(t)
        removed_triangles.append(f)
        for g in facets[t]:
            incident[g].remove(t)
            if len(incident[g]) == 1:
                free.append(g)
    return sorted(core), sorted(removed_triangles)


def unit_minor(core, facets, rng):
    rows = sorted({f for t in core for f in facets[t]})
    rng.shuffle(rows)
    position = {f: i for i, f in enumerate(rows)}
    mat = np.zeros((len(rows), len(core)), dtype=np.int64)
    for j, t in enumerate(core):
        for k, f in enumerate(facets[t]):
            mat[position[f], j] = (-1)**k
    for pivot in range(len(core)):
        block = mat[pivot:, pivot:]
        units = np.abs(block) == 1
        candidates = np.any(units, axis=1)
        if not any(candidates):
            return False
        counts = np.count_nonzero(block, axis=1)
        counts[~candidates] = len(core) + 1
        ri = int(np.argmin(counts)) + pivot
        ci = int(np.flatnonzero(np.abs(mat[ri, pivot:]) == 1)[0]) + pivot
        mat[[pivot, ri], :] = mat[[ri, pivot], :]
        mat[:, [pivot, ci]] = mat[:, [ci, pivot]]
        # Every accepted update fits in int64 under the enforced bound.
        mat[pivot+1:, pivot+1:] -= (
            mat[pivot+1:, pivot, None] * mat[pivot, pivot] * mat[pivot, pivot+1:]
        )
        if np.abs(mat[pivot+1:, pivot+1:]).max(initial=0) > 10**7:
            return False
    return True


def run(m, samples, seed, spacing):
    rng = random.Random(seed)
    facets, table, base = boundary_tables(m)
    present = set(base)
    counts = Counter()
    nonempty_sizes = []
    for sample in range(samples):
        for _ in range(spacing*len(base)):
            j = rng.randrange(len(facets))
            if j in present:
                continue
            pivots = np.flatnonzero(np.abs(table[:, j]) == 1)
            if not pivots.size:
                continue
            i = int(rng.choice(pivots))
            old = table[i].copy()
            scale = table[:, j] * int(old[j])
            scale[i] = 0
            changed = np.flatnonzero(scale)
            trial = table[changed] - scale[changed, None] * old
            # Bound entries in all future arithmetic as well.
            if np.abs(trial).max(initial=0) > 500:
                counts['rejected_large_exchange'] += 1
                continue
            table[changed] = trial
            table[i] *= int(old[j])
            present.remove(base[i])
            base[i] = j
            present.add(j)
            counts['basis_swaps'] += 1
        core, removed_triangles = collapsed_core(base, facets, rng)
        if core:
            nonempty_sizes.append(len(core))
            if any(unit_minor(core, facets, rng) for _ in range(8)):
                counts['nonempty_core_unit'] += 1
            else:
                counts['unresolved'] += 1
                data = {'m': m, 'seed': seed, 'index': sample, 'original_basis': base, 'core': core,
                        'removed_triangles': removed_triangles}
                target = Path(__file__).parent / f'reverse-unresolved-{m}-{seed}-{sample}.json'
                target.write_text(json.dumps(data))
        else:
            counts['empty_core'] += 1
    return {'m': m, 'samples': samples, 'seed': seed, 'spacing': spacing, 'counts': dict(counts),
            'nonempty_range': [min(nonempty_sizes), max(nonempty_sizes)] if nonempty_sizes else []}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m', type=int)
    parser.add_argument('samples', type=int)
    parser.add_argument('seed', type=int)
    parser.add_argument('--spacing', type=int, default=2)
    print(json.dumps(run(**vars(parser.parse_args()))), flush=True)
