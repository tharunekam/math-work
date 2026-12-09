#!/usr/bin/env python3
"""Exact arithmetic checks for the analytic transfer-cut proof. No Lean verdict."""
from fractions import Fraction as Q
from itertools import combinations
import json

def bound(n):
    return max(min(Q(9*r,8),Q(2*n-r,2)) for r in range(1,n+1))

def check_det(n, a, upper):
    divisor=2**(n-a)*3**(a+1)
    # Hadamard bound on determinant squared, compared exactly.
    upper2=upper**(n-1)
    assert upper2 < divisor**2, (n,a,upper2,divisor)
    return dict(n=n,min_binary_rank=a,mean_weight_bound=str(upper),
                determinant_squared_bound=str(upper2),minimum_divisor=divisor)

rows=[]
for n in range(3,12):
    a=n.bit_length() # ceil(log2(n+1))
    rows.append(check_det(n,a,bound(n)))
rows.append(check_det(12,5,bound(12)))
for n in (12,13):
    rows.append(check_det(n,4,Q(8*(n-1)-(15-n)*(n-7),n-1)))

# Independent finite support replay for the binary rank-four special case.
# GL(4,2) sends an omitted triple to either {1,2,3} (dependent)
# or {1,2,4} (independent); an omitted pair to {1,2}.
# A simultaneous dual transformation of column labels preserves every dot product.
# All column omissions are explicitly covered; every possible nonzero pivot is checked.
labels=range(1,16)
D={(x,y): (x&y).bit_count()&1 for x in labels for y in labels}
supports=[]
for n,omit_x_reps in [(12,[(1,2,3),(1,2,4)]),(13,[(1,2)])]:
    cnt=pivots=0; max_total=0; worst_best_product=0
    ceiling=8*(n-1)-(15-n)*(n-7)
    for ox in omit_x_reps:
        X=[x for x in labels if x not in ox]
        for oy in combinations(labels,15-n):
            Y=[y for y in labels if y not in oy]
            masks=[sum(D[x,y]<<j for j,y in enumerate(Y)) for x in X]
            assert len(set(masks))==n and all(masks)
            best=None
            for i,mask in enumerate(masks):
                for j in range(n):
                    if not ((mask>>j)&1): continue
                    weights=[(m ^ mask if ((m>>j)&1) else m).bit_count()
                             for k,m in enumerate(masks) if k!=i]
                    total=sum(weights)
                    assert total<=ceiling,(n,ox,oy,i,j,total,ceiling)
                    product=1
                    for weight in weights: product*=weight
                    if best is None or product<best: best=product
                    max_total=max(max_total,total); pivots+=1
            assert best is not None
            worst_best_product=max(worst_best_product,best);cnt+=1
    divisor=2**(n-4)*3**5
    assert worst_best_product<divisor**2
    supports.append(dict(n=n,representative_support_matrices=cnt,pivots=pivots,
                         max_total_residual_weight=max_total,analytic_ceiling=ceiling,
                         max_minimum_row_norm_product=worst_best_product,
                         minimum_divisor_squared=divisor**2))
print(json.dumps(dict(exact_inequalities=rows,independent_binary_support_replay=supports,
                      status='passed; analytic supporting lemma only, not Lean acceptance'),indent=2))
