"""Exact audit of the opposite-row defect gap; reuses the G23 matrix generator."""
import contextlib
import io
import json
from collections import defaultdict
import numpy as np
try:
    import fixed_excess_completion_audit as baseline
except ModuleNotFoundError:
    import erdos552_fixed_excess_completion_audit as baseline

original = baseline.gap
stats = dict(nonzero_controls=0, opposite_class_checks=0, external_two_rows=0,
             equality_cases=0, unit_row_checks=0, unit_rows_with_unit_neighbor=0, unit_neighbor_incidence_checks=0, asymptotic_bound_controls=0, minimum_p_minus_2d_by_degree={},
             minimum_3m_minus_4d_by_degree={}, per_degree={},
             extremal_small_control=None)

def gap(B, counts):
    d = int(B[0].sum())
    if len(B) <= 300:
        p = original(B, counts)
        if not p:
            return p
        E = B @ B - (d-1)*np.eye(len(B),dtype=np.int64) - np.ones_like(B)
    else:
        from scipy.sparse import csr_matrix
        n = len(B)
        assert n==d*d-d+1 and np.array_equal(B,B.T) and np.all(B.sum(1)==d)
        assert np.all((B==0)|(B==1))
        X = csr_matrix(B)
        E = (X@X).toarray()-1
        E[np.diag_indices(n)] -= d-1
        assert not np.any(np.diag(E)) and not np.any(E.sum(1))
        ES = csr_matrix(E)
        assert ((X@ES)-(ES@X)).nnz==0
        p = int(np.maximum(E,0).sum())
        if not p:
            return p
    S = np.flatnonzero(np.any(E,axis=1))
    m = len(S)
    r = B[:,S].sum(1)
    outside = np.ones(len(B),dtype=bool); outside[S] = False
    assert not np.any(r[outside] == 1)
    delta = int(((r[S]-1)**2).sum() + (r[outside]*(r[outside]-2)).sum())
    assert delta == m*(m-d)
    pi = np.maximum(E,0).sum(1)
    classes = defaultdict(list)
    for i in S:
        row = tuple(int(x) for x in E[i,S]); neg = tuple(-x for x in row)
        classes[min(row,neg)].append((int(i),row==min(row,neg)))
    g = max(map(len,classes.values()))
    assert m >= 4
    for rows in classes.values():
        h = len(rows); idx = [i for i,_ in rows]
        i = idx[0]
        k = int(np.flatnonzero(E[i]>0)[0]); l = int(np.flatnonzero(E[i]<0)[0])
        assert k not in idx and l not in idx
        assert int(pi[k]+pi[l]) >= h
        assert h <= min(m-2,p-m+2)
        stats['opposite_class_checks'] += 1
    cap = sum(sum(s for _,s in rows)*sum(not s for _,s in rows) for rows in classes.values())
    two = np.flatnonzero(outside & (r==2)); seen = set()
    for x in two:
        i,j = (int(k) for k in S[B[x,S]==1])
        assert np.array_equal(E[i],-E[j]) and E[i,j]==0
        assert (i,j) not in seen; seen.add((i,j))
    T = len(two)
    assert T <= cap and 4*cap <= m*g
    assert cap <= (m-2)**2//4+1
    assert d*m <= m+delta+2*T
    assert 4*d <= 3*m+2
    assert 4*d*m <= 3*m*m-2*m+8
    assert 4*d <= m+p+4
    assert p >= 2*d-2 and p%2==0
    if p == 2*d-2:
        stats['equality_cases'] += 1
        assert m==p and g==2 and 2*T==m
        assert all(len(rows)==2 and rows[0][1]!=rows[1][1] for rows in classes.values())
        for rows in classes.values():
            i,j=(x for x,_ in rows)
            assert int(pi[i])==int(pi[j])==1
            assert np.count_nonzero(E[i])==2
        assert not np.any(r[outside]%2)
        assert not np.any(r[outside]>2) and not np.any(r[S]>2)
        assert d<=3
        if stats['extremal_small_control'] is None:
            stats['extremal_small_control'] = B.tolist()
    if d>=4:
        assert p>=2*d
    unit = set(int(i) for i in S if pi[i]==1)
    heavy = set(map(int,S))-unit
    good = set()
    for i in unit:
        js = set(map(int,np.flatnonzero(E[i])))
        assert len(js)==2 and set(E[i,list(js)])=={-1,1}
        stats['unit_row_checks'] += 1
        jset = js & unit
        if jset:
            good.add(i)
            j = min(jset)
            k, = (int(k) for k in np.flatnonzero(E[j]) if k!=i)
            ext = np.flatnonzero(outside & (B[:,i]==1))
            assert np.all(B[ext,k]==1)
            assert len(ext)<=1+E[i,k]<=2
            stats['unit_neighbor_incidence_checks']+=len(ext)
    assert len(unit-good)<=sum(int(pi[i]) for i in heavy)
    assert len(good)>=4*m-3*p
    assert len(heavy)<=p-m-g+4
    assert len(good)>=4*m-3*p+2*g-8
    assert len(good)>=8*d-3*p-12
    if d>=4:
        assert (4*m-3*p)*(d-3)**2 <= delta
        assert (16*d-16-7*p)*(d-3)**2 <= delta
        assert (8*d-3*p-12)*(d-3)**2 <= delta
    if d>=54:
        assert 3*p>=8*d-16
        stats['asymptotic_bound_controls']+=1
    stats['unit_rows_with_unit_neighbor']+=len(good)
    stats['nonzero_controls']+=1
    stats['external_two_rows']+=T
    key=str(d)
    stats['per_degree'][key]=stats['per_degree'].get(key,0)+1
    for name,v in [('minimum_p_minus_2d_by_degree',p-2*d),('minimum_3m_minus_4d_by_degree',3*m-4*d)]:
        stats[name][key]=min(stats[name].get(key,v),v)
    return p

if __name__=='__main__':
    baseline.gap=gap
    with contextlib.redirect_stdout(io.StringIO()):
        baseline.run()
    # Large genuine matrix controls: odd-prime polarity and degree-preserving switches.
    import random
    for q in (53,59):
        pts = np.array([(1,a,b) for a in range(q) for b in range(q)] + [(0,1,a) for a in range(q)] + [(0,0,1)], dtype=np.int32)
        B = ((pts @ pts.T) % q == 0).astype(np.int32)
        assert gap(B,{}) == 0
        rng=random.Random(q)
        # Sample existing nonloop edges, avoiding the quadratic Python edge list.
        for _ in range(2):
            while True:
                a,c = rng.sample(range(len(B)),2)
                b = rng.choice(np.flatnonzero(B[a]).tolist())
                e = rng.choice(np.flatnonzero(B[c]).tolist())
                if len({a,b,c,e})==4 and not B[a,c] and not B[b,e]:
                    break
            B[a,b]=B[b,a]=B[c,e]=B[e,c]=0
            B[a,c]=B[c,a]=B[b,e]=B[e,b]=1
            assert gap(B,{}) > 0
    print(json.dumps(stats,indent=2,sort_keys=True))
