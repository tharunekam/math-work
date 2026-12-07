r"""
# A signed-weight obstruction that escapes every rounded subset cut

For a candidate zero-codegree leave $L$ of a simple $k$-regular $C_4$-free graph on $N$ vertices, let $H=J-I-L$ and $M=kI+H$. A genuine host with adjacency $A$ has $A^2=M$. Consequently, for every $x\in\mathbb Z^N$,
\[
x^TMx\ \ge\ \mu_N\!\left(k\sum_i x_i\right),\qquad
\mu_N(t)=(N-r)q^2+r(q+1)^2,\quad t=Nq+r,\quad 0\le r<N .
\]
Indeed $Ax$ has integer coordinates summing to $t$, and the minimum squared norm occurs when the entries differ by at most one. This is equivalent to $N x^TMx-t^2\ge r(N-r)$. Its indicator specialization is W103's rounded cut theorem. [Prior theorem](https://github.com/tharunekam/math-work/blob/b5edec9482d89d10e85eec5fe331bc15922c546c/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/excess-spectral/LeaveCutEnergy.lean#L94)

## A 12-vertex witness

Set $k=3$. Number the vertices from 0 through 11 and read bit $j$ of row $i$ as the adjacency of $i,j$. The leave rows are

```
3210 677 426 2373 3488 1110 2856 535 604 1474 2609 1113
```

This is a connected simple 5-regular graph. Enumerating the 4,096 subsets gives the following exact cut profile. Complementation handles the other sizes.

| Subset size | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum crossing edges | 0 | 5 | 8 | 9 | 10 | 11 | 12 |
| W103 rounded lower bound | 0 | 5 | 8 | 9 | 8 | 11 | 12 |

The leading principal determinants of $M=2I+J-L$ are $3,9,24,64,128,272,569,1017,1008,1895,2090,216$. Sylvester's criterion gives positive definiteness, so the nonconstant spectrum of $L$ is strictly below 2.

Take $P=\{3,6,8,11\}$ and $Q=\{1,7\}$. In $H$ all eight $P$–$Q$ pairs are edges, with one edge inside $P$ and none inside $Q$. For $x=1_P-1_Q$ the result is
\[
\sum x_i=2,\qquad x^TMx=3(4+2)+2(1+0-8)=4.
\]
A genuine $Ax$ would have sum 6 and squared norm at least 6. More generally a signed witness on any disjoint $P,Q$ gives the local necessary condition
\[
e_H(P,Q)\le e_H(P)+e_H(Q)+ k\min(|P|,|Q|).
\]
It follows from $\sum (Ax)_i^2\ge|\sum(Ax)_i|$. The local obstruction in the example is $8>1+0+6$.

## An infinite fixed-degree family

Use $t$ disjoint copies of $H$ as the common-neighbor graph. Its candidate Gram matrix is the direct sum of $t$ copies of $M$, and its leave joins distinct blocks completely. Every subset still passes the rounded bound. Decompose its indicator by block, apply the 12-vertex result to each, and concatenate minimizers to see that $\sum_j\mu_{12}(z_j)\ge\mu_{12t}(\sum_jz_j)$. The same signed witness inside a single block continues to have Gram norm 4 and total neighbor-count sum 6. The gap remains positive at every order $12t$.

For even $t$, the determinant $216^t$ and the full characteristic polynomial are squares. There is also an unrestricted rational square root with row sum 3 and full trace zero. Pair identical blocks. On their two constant lines use the matrix with diagonal 0 and off-diagonal 3. On the pair of rational sum-zero spaces use $(u,v)\mapsto(Mv,u)$, which squares to $(Mu,Mv)$ and has trace zero. Combining the pairs gives the assertion. The construction imposes no self-adjointness on this rational root. These orders are a fixed-degree family, outside the growing-degree Ramsey scale.

## Lower orders

If $N\le k^2$, the subset inequalities imply the signed inequalities for every integer vector. The normalized energy $x^TMx-(k\sum x_i)^2/N$ is
\[
\sum_{i<j}\left(L_{ij}-\frac{N-k^2}{N}\right)(x_i-x_j)^2 .
\]
All coefficients are nonnegative. Translate the integer coordinates so their minimum is zero. Squares dominate absolute differences; each absolute difference counts the thresholds separating its endpoints. Apply the subset inequality to every such threshold set. The function $g_N(t)=r(N-r)/N$, where $r=t\bmod N$, is subadditive: for residues $a,b$ the difference $g_N(a)+g_N(b)-g_N(a+b)$ is $2ab/N$ before a wrap and $2(N-a)(N-b)/N$ after a wrap. Summing the level-set bounds yields the full inequality. Translating all coordinates preserves the energy and the residue.

As a lower-order positive control with $N>k^2$, the ten-vertex Petersen host is cubic and its leave is the Petersen graph itself. The verifier constructs it on the two-element subsets of a five-element set, checks $A^2=2I+J-L$ entry by entry and checks all 1,024 indicator cuts. The explicit host proves the signed inequality for every integer vector. No order-minimality is asserted for the 12-vertex example.
"""
from itertools import combinations
import json

LEAVE_ROWS = (3210,677,426,2373,3488,1110,2856,535,604,1474,2609,1113)
POSITIVE = {3,6,8,11}
NEGATIVE = {1,7}


def integer_minimum(order, total):
    quotient, remainder = divmod(total,order)
    return (order-remainder)*quotient**2 + remainder*(quotient+1)**2


def positive_pivots(matrix):
    """The i-th Bareiss pivot is the i-th leading principal determinant."""
    a = [row.copy() for row in matrix]
    previous = 1
    pivots = []
    for i in range(len(a)):
        pivot = a[i][i]
        assert pivot > 0
        pivots.append(pivot)
        for j in range(i+1,len(a)):
            for h in range(i+1,len(a)):
                value = pivot*a[j][h] - a[j][i]*a[i][h]
                assert value % previous == 0
                a[j][h] = value//previous
        previous = pivot
    return pivots


def cut_profile(leave):
    order = len(leave)
    minimum = [order*order]*(order+1)
    for mask in range(1 << order):
        crossing = sum((row & ~mask).bit_count() for i,row in enumerate(leave)
                       if mask >> i & 1)
        size = mask.bit_count()
        minimum[size] = min(minimum[size],crossing)
    return minimum


def rounded_bounds(order, degree):
    bounds = []
    for size in range(order+1):
        remainder = degree*size % order
        numerator = ((order-degree**2)*size*(order-size)
                     + remainder*(order-remainder))
        bounds.append(-(-numerator//order))
    return bounds


def petersen_control():
    vertices = list(combinations(range(5),2))
    host = [sum(1 << j for j,v in enumerate(vertices) if set(u).isdisjoint(v))
            for u in vertices]
    assert all(row.bit_count()==3 for row in host)
    for i,row in enumerate(host):
        for j,other in enumerate(host):
            common = (row & other).bit_count()
            assert common == (3 if i==j else 1-((row >> j)&1))
    # Thus the leave is the same graph and M is exactly host squared.
    profile = cut_profile(host)
    assert all(b>=c for b,c in zip(profile,rounded_bounds(10,3)))
    return {"order":10,"host":"Petersen","subsets_checked":1<<10,
            "minimum_cut_by_size":profile}


def verify():
    leave = LEAVE_ROWS
    order, degree = len(leave), 3
    assert all(row.bit_count()==5 for row in leave)
    assert all(not ((row >> i)&1) for i,row in enumerate(leave))
    assert all((leave[i] >> j)&1 == (leave[j] >> i)&1
               for i,j in combinations(range(order),2))
    matrix = [[(degree-1)*int(i==j)+1-((row >> j)&1) for j in range(order)]
              for i,row in enumerate(leave)]
    pivots = positive_pivots(matrix)
    profile = cut_profile(leave)
    required = rounded_bounds(order,degree)
    assert all(b>=c for b,c in zip(profile,required))

    weights = [int(i in POSITIVE)-int(i in NEGATIVE) for i in range(order)]
    norm = sum(weights[i]*matrix[i][j]*weights[j]
               for i in range(order) for j in range(order))
    total = degree*sum(weights)
    assert total==6 and norm==4 and integer_minimum(order,total)==6
    common_edge = lambda i,j: 1-((leave[i] >> j)&1)
    internal_positive = sum(common_edge(i,j) for i,j in combinations(POSITIVE,2))
    internal_negative = sum(common_edge(i,j) for i,j in combinations(NEGATIVE,2))
    crossing = sum(common_edge(i,j) for i in POSITIVE for j in NEGATIVE)
    assert (internal_positive,internal_negative,crossing)==(1,0,8)
    assert sum(matrix[i][j] for i in range(order) for j in range(order))==order*degree**2
    return {"order":order,"degree":degree,"leave_degree":5,"leave_row_masks":leave,
            "subsets_checked":1<<order,"minimum_cut_by_size":profile,
            "rounded_minimum_by_size":required,"leading_principal_minors":pivots,
            "positive_vertices":sorted(POSITIVE),"negative_vertices":sorted(NEGATIVE),
            "weight_sum":sum(weights),"neighbor_count_sum":total,"gram_norm":norm,
            "minimum_integer_norm":integer_minimum(order,total),
            "scaled_variance":order*norm-total**2,
            "scaled_minimum":(total%order)*(order-total%order),
            "petersen_control":petersen_control()}


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
