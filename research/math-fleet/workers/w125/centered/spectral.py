"""Bracket the Perron root of each trimmed graph with exact integer row tests."""
from math import ceil, floor
from check_bounds import RATIOS, trimmed_graph
import json
import numpy as np
from scipy.sparse import csr_matrix, eye
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import spsolve

SCALE = 1000000


def bounds(graph):
    n = len(graph)
    rows = [i for i, row in enumerate(graph) for _ in row]
    cols = [j for row in graph for j in row]
    mat = csr_matrix(([1.0]*len(cols), (rows, cols)), shape=(n, n))
    size, labels = connected_components(mat, directed=True, connection='strong')
    proofs = []
    for component in range(size):
        idx = np.flatnonzero(labels == component)
        small = mat[idx, :][:, idx]
        if small.nnz <= len(idx):
            # A singleton with no loop has root 0, and a simple cycle has root 1.
            continue
        eye_c = eye(len(idx), format='csc'); unit = np.ones(len(idx))
        lo, hi = 1.0, 2.0
        while hi-lo > 1e-10:
            x = (lo+hi)/2.0
            if np.all(spsolve(eye_c*x-small, unit) > 0): hi = x
            else: lo = x
        low = floor(SCALE*lo); high = ceil(SCALE*hi)
        # Positive test vectors above and below the simple spectral pole.
        vector_hi = spsolve(eye_c*(high/SCALE)-small, unit)
        vector_lo = spsolve(small-eye_c*(low/SCALE), unit)
        def integral(v):
            if not np.all(v > 0): raise ValueError('nonpositive candidate')
            return [int(round(x*100000)) for x in v]
        vv, ww = integral(vector_lo), integral(vector_hi)
        loc = {int(s):i for i,s in enumerate(idx)}
        edges = [[loc[t] for t in graph[int(s)] if t in loc] for s in idx]
        assert min(vv)>0 and min(ww)>0
        assert all(SCALE*sum(vv[t] for t in row) > low*vv[i] for i,row in enumerate(edges))
        assert all(SCALE*sum(ww[t] for t in row) < high*ww[i] for i,row in enumerate(edges))
        proofs.append({"vertices": list(map(int, idx)), "lower": low, "upper": high,
                       "lower_weight": vv, "upper_weight": ww})
    return proofs

if __name__=='__main__':
    out = {f'{u}/{v}': bounds(trimmed_graph(u, v)) for u, v in RATIOS}
    print(json.dumps({'denominator': SCALE, 'component_bounds': out},indent=2))
