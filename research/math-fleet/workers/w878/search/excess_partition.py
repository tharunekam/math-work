"""Classify the 4 by 4 excess incidence matrices under color-preserving relabeling.

Bit 4*r+c denotes excess point r incident with excess line c.  Every
cycle in this induced graph has even length at most eight. A bipartite
graph of girth at least ten therefore has an acyclic excess matrix.
None of the three putative full models is used to enumerate these cases.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
import argparse
import hashlib
import json

PERMS = tuple(permutations(range(4)))
ROWS = {
    perm: [sum((bool(row & (1 << col))) << perm[col] for col in range(4))
           for row in range(16)]
    for perm in PERMS
}

def rows(mask):
    return [(mask >> (4 * r)) & 15 for r in range(4)]

def canonical(mask):
    """Smallest integer among all 576 independent row and column permutations."""
    best = 65536
    for targets in ROWS.values():
        renumbered = sorted((targets[r] for r in rows(mask)), reverse=True)
        best = min(best, sum(row << (4 * i) for i, row in enumerate(renumbered)))
    return best

def admissible(mask):
    adj = rows(mask)
    if any(row.bit_count() > 3 for row in adj):
        return False
    if any(sum((row >> c) & 1 for row in adj) > 3 for c in range(4)):
        return False
    parent = list(range(8))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for r, row in enumerate(adj):
        for c in range(4):
            if row & (1 << c):
                u, v = root(r), root(c + 4)
                if u == v:
                    return False
                parent[u] = v
    return True

def orbit(mask):
    result = set()
    for transform in ROWS.values():
        row_values = [transform[v] for v in rows(mask)]
        for perm in PERMS:
            result.add(sum(row_values[j] << (4 * i) for i, j in enumerate(perm)))
    return result

def compute():
    reps = []
    checked = set()
    feasible = {mask for mask in range(65536) if admissible(mask)}
    for mask in sorted(feasible):
        if mask in checked:
            continue
        members = orbit(mask)
        assert min(members) == mask == canonical(mask)
        assert members <= feasible and not members.intersection(checked)
        checked.update(members)
        reps.append({'mask': mask, 'edges': mask.bit_count(), 'orbit_size': len(members)})
    assert checked == feasible
    return dict(mask_bit='4*r+c', masks_tested=65536, admissible_masks=len(feasible),
                canonical_count=len(reps),
                orbit_count_by_edge=dict(sorted(Counter(x['edges'] for x in reps).items())),
                representatives=reps)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    result = compute()
    data = json.dumps(result, sort_keys=True, indent=2)+'\n'
    if args.out:
        args.out.write_text(data)
    print('masks',result['masks_tested'],'admissible',result['admissible_masks'],
          'orbits',result['canonical_count'],'SHA-256',hashlib.sha256(data.encode()).hexdigest())
    print('orbits by number of edges',result['orbit_count_by_edge'])
