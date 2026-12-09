"""Exact integer audit for the new transversal exact-cover rigidity argument.
Requires numpy, scipy, networkx. No floating point matrix or eigenvalue checks.
"""
import itertools
import json
import random
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix


def covers(rows, block_sizes):
    """Return exact covers of the rows (column sets as tuples)."""
    b = sum(block_sizes)
    masks = [0] * b
    for i, row in enumerate(rows):
        for v in row:
            masks[v] |= 1 << i
    assert all(masks)
    full = (1 << len(rows)) - 1
    out = []
    def visit(used, picked):
        if used == full:
            out.append(tuple(sorted(picked)))
            return
        missing = full ^ used
        i = (missing & -missing).bit_length() - 1
        for v in rows[i]:
            if not used & masks[v]:
                visit(used | masks[v], picked + (v,))
    visit(0, ())
    assert len(out) == len(set(out))
    return out, [u.bit_count() for u in masks]


def incidence_check(rows, sizes, stat):
    if not rows:
        return
    m = len(sizes)
    b = sum(sizes)
    blocks = []
    i = 0
    for size in sizes:
        blocks.append(tuple(range(i, i + size)))
        i += size
    block_of = {v: i for i, block in enumerate(blocks) for v in block}
    seen = set()
    degrees = [0] * b
    for row in rows:
        assert len(row) == m and len(set(row)) == m
        assert [block_of[v] for v in row] == list(range(m))
        for v in row:
            degrees[v] += 1
        for pair in itertools.combinations(row, 2):
            if pair in seen:
                return  # not a linear incidence system
            seen.add(pair)
    if not all(degrees):
        return
    cc, ds = covers(rows, sizes)
    assert ds == degrees
    D, sigma = max(ds), min(ds)
    threshold = D * (b - m * sigma)
    strict = len(rows) > threshold
    mixed = 0
    for p in cc:
        assert sum(ds[v] for v in p) == len(rows)
        if p not in blocks:
            mixed += 1
            assert len({block_of[v] for v in p}) >= 2
            assert all(sum(v in block for v in p) + sigma <= len(block) for block in blocks)
            assert len(p) + m * sigma <= b
            assert len(rows) <= threshold
    assert all(block in cc for block in blocks)
    if strict:
        assert sorted(cc) == sorted(blocks)
    stat['valid_systems'] += 1
    stat['exact_covers'] += len(cc)
    stat['mixed_covers'] += mixed
    stat['strict_systems'] += int(strict)
    stat['equality_mixed_systems'] += int(len(rows) == threshold and mixed > 0)
    return dict(s=len(rows), b=b, m=m, D=D, sigma=sigma, threshold=threshold,
                covers=len(cc), mixed=mixed, strict=strict)


def exhaustive_incidence():
    st = dict(valid_systems=0, exact_covers=0, mixed_covers=0, strict_systems=0,
              equality_mixed_systems=0)
    counts = 0
    for sizes in [(2, 2), (3, 3), (4, 4), (2, 2, 2)]:
        blocks = []
        start = 0
        for q in sizes:
            blocks.append(range(start, start + q))
            start += q
        possible = list(itertools.product(*blocks))
        for mask in range(1 << len(possible)):
            rows = [row for i, row in enumerate(possible) if mask >> i & 1]
            incidence_check(rows, sizes, st)
            counts += 1
    st['systems_enumerated'] = counts
    return st


def incidence_controls():
    st = dict(valid_systems=0, exact_covers=0, mixed_covers=0, strict_systems=0,
              equality_mixed_systems=0)
    rng = random.Random(552)
    dense, equality = [], []
    for q in [5, 7, 11, 17, 31]:
        for m in [2, 3, min(6, q)]:
            rows = [tuple(j * q + (x + j * y) % q for j in range(m))
                    for x in range(q) for y in range(q)]
            a = incidence_check(rows, [q]*m, st)
            assert a['strict'] and a['covers'] == m
            dense.append(a)
            # Delete at most q/3 rows; columns retain high degrees, strictness holds
            # for the larger q, and any small non-strict case is still audited.
            remove = set(rng.sample(range(len(rows)), q//3))
            retained = [row for i, row in enumerate(rows) if i not in remove]
            a = incidence_check(retained, [q]*m, st)
            assert a is not None
            dense.append(a)
    for a in [1, 2, 3, 8, 16]:
        # Two disjoint complete bipartite graphs with equal part sizes a.
        rows = [(x, 2*a+y) for x in range(2*a) for y in range(2*a) if x//a == y//a]
        v = incidence_check(rows, [2*a, 2*a], st)
        assert v['s'] == v['threshold'] and v['mixed'] == 2 and not v['strict']
        equality.append(v)
    return dict(stats=st, dense_transversal_controls=dense, sharp_equality_controls=equality)


def polarity(q):
    pts = np.array([(1,x,y) for x in range(q) for y in range(q)] +
                   [(0,1,x) for x in range(q)] + [(0,0,1)], dtype=np.int64)
    x,y,z = pts.T
    A = ((x[:,None]*z + z[:,None]*x - 2*y[:,None]*y) % q == 0).astype(np.int64)
    absolute = np.flatnonzero(A.diagonal())
    np.fill_diagonal(A, 0)
    return A, absolute


def graph_square(A):
    M = csr_matrix(A, dtype=np.int64)
    return (M @ M).toarray()


def check_graph(A, st, origin):
    n = len(A)
    if n == 0:
        return
    assert not A.diagonal().any() and np.array_equal(A,A.T)
    g = A.sum(1); D = int(g.max()); m = D*(D-1)+1-n
    if m < 1 or D <= m+1:
        return
    B = graph_square(A)
    off = B - np.diag(g)
    if off.max() > 1:
        return
    f = D-g; L = 1-np.eye(n,dtype=np.int64)-off; ell=L.sum(1)
    T = np.flatnonzero(f>0); H = np.flatnonzero(f==0)
    S = np.flatnonzero((f==0)&(ell==0)); s = len(S)
    F, b = int(f.sum()), len(T); e = F-b; h = int(f.max()); t = n-s
    Af = A@f; x = Af[T]; y = Af[H]-m; Y = int(y.sum()); X = int(x.sum())+Y
    F2=int(f@f); F3=int(f@(f*f))
    assert np.array_equal(ell,(D-1)*f+Af-m)
    assert np.all(ell[T]>0) and np.all(y>=0) and np.all(Af[S]==m)
    assert X == D*F-F2-m*(n-b)
    bracket=F*F+m*F-F3-int(f[T]@x)+h*Y-m*m*(n-b)
    assert X*X <= t*bracket
    sdeg=A[:,S].sum(1); Z=int((D-sdeg[T]).sum())
    assert Z <= F+X+m*t
    c=int(np.sum(sdeg[T]==0))
    assert (2*(D-1)-m)*(e-(h-1)*c) <= b*(F-m*D+m)+m*Z
    st['eligible_graphs']+=1
    st['moment_checks']+=1
    if s==0:
        return
    st['graphs_with_isolates']+=1
    # Verify the commutator on each isolate, using integer sparse multiplication.
    assert np.array_equal(csr_matrix(A[S,:])@L, (1-A[S,:])*f)
    # Test all integral thresholds a=0,...,D, plus the theorem's a=D/(4m).
    # Store as rational numerator/denominator to avoid floating point.
    for anum, aden in [(a,1) for a in range(D+1)]+[(D,4*m)]:
        good=T[(f[T]==1)&(aden*(D-sdeg[T])<=anum)]
        bad=np.setdiff1d(T,good,assume_unique=True); p=len(bad); bp=len(good)
        assert bp==b-p
        if not len(good):
            continue
        if len(bad):
            Sp=S[~np.any(A[np.ix_(S,bad)],axis=1)]
        else:
            Sp=S
        sp=len(Sp)
        Xmat=A[np.ix_(Sp,good)]
        sigma=int(Xmat.sum(0).min())
        assert sp>=s-D*p
        assert sigma*aden >= (D-p)*aden-anum
        st['threshold_checks']+=1
        if not sp or sigma<=0:
            continue
        st['nonempty_incidence_checks']+=1
        assert np.all(Xmat.sum(1)==m)
        assert not L[np.ix_(good,H)].any()
        M=L[np.ix_(good,good)]+np.eye(bp,dtype=np.int64)
        assert np.all(Xmat@M==1)
        # All anchors give partitions. Test each distinct row pattern, not repeats.
        for anchor in np.unique(Xmat,axis=0):
            ids=np.flatnonzero(anchor)
            assert len(ids)==m
            blocks=M[:,ids].T
            assert np.all(blocks.sum(0)==1)
            assert np.all(Xmat@blocks.T==1)
            st['anchor_partition_checks']+=1
            # Check the injection-based inequality for each mixed closed leave cover.
            for v in range(bp):
                mask=M[:,v]
                pc=blocks@mask
                if np.count_nonzero(pc)>1:
                    st['mixed_closed_cover_checks']+=1
                    assert np.all(pc+sigma<=blocks.sum(1))
                    assert sp<=D*(bp-m*sigma)
            if sp>D*(bp-m*sigma):
                st['strict_anchor_checks']+=1
                assert np.array_equal(M,blocks.T@blocks)
        if sp>D*(bp-m*sigma) or m==1:
            st['clique_extension_checks']+=1
            if m>1:
                st['multiblock_clique_extensions']+=1
            anchor=np.flatnonzero(Xmat[0])
            blocks=M[:,anchor].T
            assert np.array_equal(M,blocks.T@blocks)
            assert np.all(blocks.sum(0)==1)
            E=np.zeros((n+m,n+m),dtype=np.int64)
            E[:n,:n]=A; E[n:,good]=blocks; E[good,n:]=blocks.T
            EE=graph_square(E)-np.diag(E.sum(1))
            assert EE.max()<=1
            assert E.sum()==D*n-F+2*bp
            if D>=15:
                assert 2*bp<=F+D*(m-1)
                st['large_extremal_budget_checks']+=1
            if len(st['examples'])<12 or (m>1 and not any(v['m']>1 for v in st['examples'])) or (D>=15 and not any(v['D']>=15 for v in st['examples'])):
                st['examples'].append(dict(origin=origin,N=n,D=D,m=m,F=F,b=b,e=e,s=s,
                    p=p,bp=bp,sp=sp,sigma=sigma,threshold=D*(bp-m*sigma),
                    extension_gap=2*bp-F-D*(m-1),a=[anum,aden]))
        if D>=15 and s>D*p and (D-p)*aden>anum and 2*(b-p)>F+D*(m-1):
            st['strict_gap_threshold_checks']+=1
            assert s*aden<=D*(aden*(b-m*D+m*p)+m*anum)


def graph_audit():
    keys=['eligible_graphs','moment_checks','graphs_with_isolates','threshold_checks',
          'nonempty_incidence_checks','anchor_partition_checks','mixed_closed_cover_checks',
          'strict_anchor_checks','clique_extension_checks','multiblock_clique_extensions',
          'large_extremal_budget_checks','strict_gap_threshold_checks']
    st={k:0 for k in keys}; st['examples']=[]
    atlas=nx.graph_atlas_g()
    for G in atlas:
        check_graph(nx.to_numpy_array(G,dtype=np.int64),st,'atlas')
    rng=random.Random(552); controls=0
    for q in [3,5,7,11,13,17,19]:
        A,abspts=polarity(q); n=len(A)
        for m in range(1,min(q,8)):
            sets=[list(abspts[:m]),list(np.setdiff1d(np.arange(n),abspts)[:m])]
            sets += [rng.sample(range(n),m) for _ in range(4)]
            for deleted in sets:
                keep=np.ones(n,dtype=bool);keep[deleted]=False
                check_graph(A[np.ix_(keep,keep)],st,f'polarity-q{q}');controls+=1
    st.update(atlas_considered=len(atlas),polarity_deletion_controls=controls)
    return st


def main():
    print(json.dumps(dict(exhaustive_incidence=exhaustive_incidence(),
                          incidence_controls=incidence_controls(),graph_audit=graph_audit(),
                          all_passed=True),sort_keys=True,indent=2))

if __name__=='__main__':
    main()
