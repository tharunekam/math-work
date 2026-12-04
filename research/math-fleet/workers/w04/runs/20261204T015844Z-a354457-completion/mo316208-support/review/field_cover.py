"""Certify finite-field incidence ranks, nullvectors and endpoint pairs at C181."""

import hashlib
import json
from collections import defaultdict
from pathlib import Path

import numpy as np


def reduced(w, prime):
    a = w.copy()
    origin = list(range(len(a)))
    pc = []
    for col in range(a.shape[1]):
        row = len(pc)
        available = np.flatnonzero(a[row:,col])
        if not len(available):
            continue
        i = row+int(available[0])
        origin[row],origin[i] = origin[i],origin[row]
        a[[row,i],:] = a[[i,row],:]
        a[row] = (a[row]*pow(int(a[row,col]),-1,prime))%prime
        factors = a[:,col].copy()
        factors[row] = 0
        a = (a-factors[:,None]*a[row])%prime
        pc.append(col)
    free = sorted(set(range(a.shape[1]))-set(pc))
    ns = np.zeros((len(free),a.shape[1]),dtype=np.int16)
    for j,f in enumerate(free):
        ns[j,f] = 1
        ns[j,pc] = (-a[:len(pc),f])%prime
    return origin[:len(pc)],pc,ns


def nullspace(matrix, prime):
    # Build an independent minor on a sample, then use every tile to disprove
    # incomplete putative nullvectors. Each nonterminal iteration raises rank.
    n,d = matrix.shape
    rows = np.linspace(0,n-1,min(n,d+16),dtype=int)
    while True:
        keep,piv,ns = reduced(matrix[rows],prime)
        rows = rows[keep]
        bad = np.flatnonzero(np.any((matrix@ns.T)%prime,axis=1))
        if not len(bad):
            return rows,piv,ns
        idx = np.linspace(0,len(bad)-1,min(len(bad),d),dtype=int)
        rows = np.concatenate((rows,bad[idx]))


def pack(pairs):
    by_source = defaultdict(list)
    for s,t in sorted(pairs):
        by_source[s].append(t)
    grouped = defaultdict(list)
    for s,ts in by_source.items():
        grouped[tuple(ts)].append(s)
    return [{'sources':ss,'sinks':list(ts)} for ts,ss in grouped.items()]


def run():
    folder = Path(__file__).resolve().parents[1]/'search'
    meta = json.loads((folder/'wide104.json').read_text())
    O = sorted(set(meta['free_out'])-{1,4,7})
    I = sorted(set(meta['free_in'])-{3,5})
    report = {'C':181,'forced_forward_group':[[4,-2],[7,5],[1,3]],'out':O,'in':I,
              'rank_certificate':'Retained tile indices are zero-based indices in the filtered list. The submatrix of these rows and pivot_slots is invertible over F_p. The displayed nullbasis annihilates every tile row. Slot order is all outgoing O, then all incoming I.'}
    for fname in ['wide104.triples.json','wide104.tiles.json']:
        path = folder/fname
        tiles = [group for group in json.loads(path.read_text()) if all(a in O and b in I for a,b in group)]
        A = np.zeros((len(tiles),len(O)+len(I)),dtype=np.int16)
        for j,tile in enumerate(tiles):
            for a,b in tile:
                A[j,O.index(a)] = A[j,len(O)+I.index(b)] = 1
        fields = {}
        all_pairs = {(s,t) for s in I for t in O if s!=t}
        for p in [2,3,5,7]:
            ix,piv,ns = nullspace(A,p)
            expected = ns.sum(axis=1)%p
            pairs = {(s,t) for i,s in enumerate(I) for j,t in enumerate(O) if s!=t and
                     np.array_equal((ns[:,len(O)+i]+ns[:,j])%p,expected)}
            assert len(ix)+ns.shape[0] == A.shape[1]
            assert not (A@ns.T%p).any()
            assert len(reduced(A[ix][:,piv],p)[0]) == len(piv)
            fields[p] = {'rank':len(piv),'nullity':len(ns),'syndrome':expected.tolist(),
                         'endpoint_count':len(pairs),'endpoint_classes':pack(pairs),
                         'minor_tile_indices':ix.tolist(),'pivot_slots':piv,'nullbasis':ns.tolist()}
            all_pairs &= pairs
        report[fname] = {'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'tile_count':len(tiles),
                         'fields':fields,'intersection_count':len(all_pairs),'intersection_classes':pack(all_pairs)}
    print(json.dumps(report,separators=(',',':')))


if __name__ == '__main__':
    run()
