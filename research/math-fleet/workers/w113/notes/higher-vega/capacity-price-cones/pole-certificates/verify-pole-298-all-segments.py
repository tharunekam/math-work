"""Verify the entire two-ray skeleton using physical half-selections on the original 16-site graph."""
import collections
import json
import math
from pathlib import Path
import sys
import numpy as np


def strict(a,b,c):
    """Strict copositivity for positive s,t, with weak inequalities permitted on the axes."""
    return ((a >= 0) & (b >= 0) &
            ((c > 0) | ((c == 0) & ((a+b)>0)) | ((c < 0) & (c*c < a*b))))


def balanced(x,y,graph):
    """Check that every positive mixture induces five complete adjacent twin classes of equal mass."""
    occupied = (x+y) > 0
    groups = {}
    for i in np.flatnonzero(occupied):
        groups.setdefault(tuple(graph[i,occupied]), []).append(i)
    parts = list(groups.values())
    if len(parts) != 5:return False
    reps = [g[0] for g in parts]
    reduced = graph[np.ix_(reps,reps)]
    if np.any(reduced.sum(1) != 2) or reduced.trace() != 0:return False
    for k,a in enumerate(parts):
        for l,b in enumerate(parts):
            if not np.all(graph[np.ix_(a,b)] == reduced[k,l]):return False
    return all(5*w[a].sum() == w.sum() for w in (x,y) for a in parts)


def main(source, packets):
    original = json.loads((source/'original.json').read_bytes())
    V = np.asarray(original['V'],dtype=np.int64)
    n = len(V)
    W = V.sum(1)
    G = np.array([[mask>>j & 1 for j in range(16)] for mask in original['G']],dtype=np.int64)
    assert n == 14367 and np.array_equal(G,G.T) and not np.diag(G).any()
    perm = [5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]
    lookup = {tuple(v):i for i,v in enumerate(V)}
    ref = np.asarray([lookup[tuple(v[perm])] for v in V])
    assert np.array_equal(G[np.ix_(perm,perm)],G)
    assert np.array_equal(ref[ref],np.arange(n))
    table = np.memmap(source/'rows.u16',dtype='<u2',mode='r',shape=(n,7,16))
    direct = np.memmap(source/'direct-half.u16',dtype='<u2',mode='r',shape=(n,16))
    z = np.concatenate((direct[:,None],table,table[ref][:,:,perm]),axis=1).astype(np.int16)
    assert np.all(z <= 2*V[:,None,:]) and np.all(z.sum(2) == W[:,None]) and np.all(z>=0)
    neighbors = (z@G).astype(np.int16)
    assert 2*int(W.max()) < 2**15
    d = 4*W[:,None]**2-25*(neighbors.astype(np.int64)*z).sum(2)
    assert np.all(d[:,0]>=0) and np.count_nonzero(d[:,0]==0)==26
    # Every floating matrix product below sums nonnegative integers exactly in binary64.
    max_residue = 29*int(W.max())**2
    assert max_residue**2 < 2**53
    chosen = d.argmax(1)
    ix = np.arange(n)
    primary = z[ix,chosen].astype(float)
    adjoint = neighbors[ix,chosen].T.astype(float)
    diagonal = d[ix,chosen]
    bits = np.zeros(n,dtype=np.int16)
    for i,tag in enumerate(('spectral-preserve','spectral-strict','averaged-strict','symmetric-strict')):
        packet = json.loads((packets/f'pole-298-{tag}.json').read_bytes())
        keep = np.ones(n,dtype=bool)
        keep[packet['omitted']] = False
        bits[keep] |= 1<<(2*i)
        bits[keep[ref]] |= 1<<(2*i+1)
    rem = dict((tuple(k),v) for k,v in json.loads((packets/'pole-298-segment-responses.json').read_bytes()))
    count = collections.Counter()
    for i0 in range(0,n,32):
        ii = ix[i0:i0+32]
        earlier = ii[:,None] > ix
        covered = (bits[ii,None]&bits) != 0
        count['inherited_hull'] += int((earlier & covered).sum())
        residue = 4*W[ii,None]*W-25*(primary[ii]@adjoint)
        use = strict(diagonal[ii,None],diagonal,residue)
        candidates = earlier & ~covered
        count['strict_primary'] += int((use & candidates).sum())
        p,r = np.nonzero(candidates & ~use)
        for start in range(0,len(p),2048):
            a,b = ii[p[start:start+2048]],r[start:start+2048]
            before = len(a)
            for j in range(z.shape[1]):
                for k in range(z.shape[1]):
                    if len(a)==0:break
                    c = 4*W[a]*W[b]-25*np.einsum('si,si->s',z[a,j],neighbors[b,k],dtype=np.int64)
                    survive = ~strict(d[a,j],d[b,k],c)
                    a,b = a[survive],b[survive]
            count['strict_table'] += before-len(a)
            for i,j in zip(a,b):
                witness = rem.pop((int(i),int(j)))
                if witness == 'balanced':
                    assert balanced(V[i],V[j],G)
                    count['balanced_remaining'] += 1
                else:
                    u,v = np.asarray(witness,dtype=np.int64)
                    assert all(np.all(h>=0) and np.all(h<=2*V[k]) and h.sum()==W[k]
                               for k,h in ((i,u),(j,v)))
                    a0 = 4*W[i]**2-25*u@G@u
                    b0 = 4*W[j]**2-25*v@G@v
                    c0 = 4*W[i]*W[j]-25*u@G@v
                    assert strict(a0,b0,c0)
                    count['strict_residual'] += 1
    assert not rem and sum(count.values()) == math.comb(n,2)
    return dict(original_rays=n, all_unordered_segments=sum(count.values()),**count)


if __name__=='__main__':
    print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2))
