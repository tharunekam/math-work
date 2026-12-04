"""Finite search for symmetric reflection covers, with explicit exhaustive symmetry normalization.

The target is f[i][j] = f[j][i] in Z/q. For each i != j, the q-2 values
f[j][k]-f[i][k], k != i,j, must be distinct. This is equivalent to C4-freeness
of the reflection cover P_ij(x)=f[i][j]-x.

Fiber translations normalize f[0][j]=0. Uniform translation of all entries
with i,j>0 preserves every constraint and normalizes one internal edge to zero.
Permuting the other internal vertices sorts row1; hence enumerate subsets
containing zero in that row, followed by all remaining internal edges.
"""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys
import time

def search(q):
    if q < 3:
        raise ValueError('q must be at least 3')
    f = [[None for _ in range(q)] for _ in range(q)]
    for j in range(1,q):
        f[0][j] = f[j][0] = 0
    rest = [(i,j) for i in range(2,q) for j in range(i+1,q)]
    nodes = 0
    row_patterns = 0
    def valid():
        for i in range(q):
            for j in range(i+1,q):
                used = set()
                for k in range(q):
                    if k in (i,j) or f[i][k] is None or f[j][k] is None:
                        continue
                    d = (f[j][k] - f[i][k]) % q
                    if d in used:
                        return False
                    used.add(d)
        return True
    def recurse(pos):
        nonlocal nodes
        nodes += 1
        if pos == len(rest):
            return [row[:] for row in f]
        i,j = rest[pos]
        for value in range(q):
            f[i][j] = f[j][i] = value
            if valid():
                result = recurse(pos+1)
                if result is not None:
                    return result
        f[i][j] = f[j][i] = None
        return None
    for others in combinations(range(1,q), q-3):
        row_patterns += 1
        for j, value in zip(range(2,q), (0,) + others):
            f[1][j] = f[j][1] = value
        result = recurse(0)
        if result is not None:
            return {'q':q, 'found':True, 'exhaustive':False, 'nodes':nodes,
                    'row_patterns':row_patterns, 'matrix':result}
    return {'q':q, 'found':False, 'exhaustive':True, 'nodes':nodes,
            'row_patterns':row_patterns}

if __name__ == '__main__':
    results=[]
    for q in map(int,sys.argv[1:]):
        started=time.monotonic()
        result=search(q)
        result['seconds']=round(time.monotonic()-started,4)
        results.append(result)
        print(json.dumps(result),flush=True)
    root=Path(__file__).parent
    (root/'cover_reflections_results.json').write_text(json.dumps({
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'results':results, 'lean_verified':False,
    },indent=2)+'\n')
