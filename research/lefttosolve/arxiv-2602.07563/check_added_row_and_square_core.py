"""Exact finite checks of the one-row and two-surplus replacement criteria.

Run: python3 check_added_row_and_square_core.py
These are finite combinatorial checks; the universal identities require proofs.
"""
from itertools import combinations, permutations, product
from functools import lru_cache
from random import Random
import json

@lru_cache(None)
def supports(rows, cols, k):
    return tuple(tuple(zip(rs,cs)) for rs in combinations(rows,k)
                 for cs in permutations(cols,k))

def optimum(a,k,rows=None,cols=None):
    if k==0:return 0
    rows=tuple(range(len(a))) if rows is None else tuple(rows)
    cols=tuple(range(len(a[0]))) if cols is None else tuple(cols)
    return min(sum(a[r][c] for r,c in edges) for edges in supports(rows,cols,k))

counts={"one_surplus_arrays":0,"two_surplus_arrays":0,"minor_deficit_identities":0,
        "retained_core_augmentation_identities":0,"nested_previous_values":0}

def check_rows(a,k):
    m,n=len(a),len(a[0]); base=a[:k]
    cost=optimum(base,k)
    theta=[cost-optimum(base,k-1,cols=[c for c in range(n) if c!=j]) for j in range(n)]
    assert all(t>=0 for t in theta)
    assert n*cost<=k*sum(theta) and sum(theta)<=n*cost
    retained=all(a[r][j]>=theta[j] for r in range(k,m) for j in range(n))
    assert retained==(optimum(a,k)==cost)
    counts["one_surplus_arrays"]+=1

def check_both(a,k):
    m,n=len(a),len(a[0]);core=[row[:k] for row in a[:k]]
    C=optimum(core,k)
    th=[C-optimum(core,k-1,cols=[c for c in range(k) if c!=j]) for j in range(k)]
    et=[C-optimum(core,k-1,rows=[r for r in range(k) if r!=i]) for i in range(k)]
    W=C-optimum(core,k-1)
    A=[min(a[r][j] for r in range(k,m)) for j in range(k)]
    B=[min(a[i][c] for c in range(k,n)) for i in range(k)]
    D=min(a[r][c] for r in range(k,m) for c in range(k,n))
    w=[[C-optimum(core,k-1,rows=[r for r in range(k) if r!=i],
                   cols=[c for c in range(k) if c!=j]) for j in range(k)]for i in range(k)]
    two=[[C-optimum(core,k-2,rows=[r for r in range(k) if r!=i],
                     cols=[c for c in range(k) if c!=j]) for j in range(k)]for i in range(k)]
    for i in range(k):
        assert et[i]==max(w[i])
        for j in range(k):
            assert max(0,two[i][j]-th[j]-et[i])==max(0,W+w[i][j]-th[j]-et[i])
            counts["minor_deficit_identities"]+=1
    assert all(th[j]==max(w[i][j] for i in range(k)) for j in range(k))
    assert W==max(max(row) for row in w)
    retained=(all(A[j]>=th[j] for j in range(k))
              and all(B[i]>=et[i] for i in range(k)) and D>=W
              and all(A[j]+B[i]>=two[i][j] for i in range(k)for j in range(k)))
    assert retained==(optimum(a,k)==C)
    if retained:
        assert optimum(a,k-1)==optimum(core,k-1)
        counts["nested_previous_values"]+=1
        inc=min(D,min(A[j]+B[i]-w[i][j] for i in range(k)for j in range(k)))
        assert optimum(a,k+1)-C==inc
        counts["retained_core_augmentation_identities"]+=1
    counts["two_surplus_arrays"]+=1

for k,m,n in [(2,4,2),(2,4,3),(3,4,3)]:
    for flat in product(range(2),repeat=m*n):
        check_rows([list(flat[r*n:(r+1)*n]) for r in range(m)],k)
for k,m,n in [(2,3,3),(2,3,4)]:
    for flat in product(range(2),repeat=m*n):
        check_both([list(flat[r*n:(r+1)*n]) for r in range(m)],k)
rng=Random(260207563)
for k,m,n in [(2,4,4),(3,4,4),(3,5,4)]:
    for _ in range(256):
        a=[[rng.randrange(21)for _ in range(n)]for _ in range(m)]
        check_rows(a,k)
        check_both(a,k)
print(json.dumps(counts,sort_keys=True,indent=2))
