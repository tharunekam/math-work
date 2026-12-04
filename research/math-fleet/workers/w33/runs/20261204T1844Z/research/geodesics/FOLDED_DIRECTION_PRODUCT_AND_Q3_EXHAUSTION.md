# Exact horizontal-direction folding and the complete Q3-base boundary

In the sign-twisted product from `OUTER_DIRECTION_PRODUCT_HALL.md`, an
entire horizontal direction can be optimized on a small weighted bipartite
graph independent of the outer dimension. Two independent enumerations
use this reduction to rule out positive defect under all-direction
normalization for **two Q3 base layers with strict base Hall**. This is
not an exclusion for larger base layers, nonregular outer cores, or general
directionally normalized cube graphs.

## Exact folding theorem

Use two square-free horizontal graphs `A,B` on `Q_d`, selected by even
or odd parity of `y in Q_m`. The outer edge signs are `tau(x) sigma_j(y)`,
where `tau(x)` is plus or minus one and the core `sigma` has constant
signed degree `lambda`. Assume `0<lambda<m`, so both the positive and
negative outer-edge graphs are positive-degree regular bipartite graphs.
The sign pattern need not be odd for **this folding theorem**. Assume the
current full product is square-free when applying the graph replacement
interpretation.

Fix a horizontal direction `i`. Let a horizontal site `t={x,x+i}` have
two copies in a folded graph `J_i`, one for each outer parity `p`.

1. On the even copy use the ordinary direction link `L_i(A)`; on the
   odd copy use `L_i(B)`. A link occurs when both transverse edges are
   retained in the corresponding layer.
2. Join `(t,even)` to `(t,odd)` exactly when `tau(x)=tau(x+i)`.

The graph `J_i` is bipartite: use horizontal-site parity plus the outer
parity. Give folded site `(t,p)` the weight

\[
w_i^{H_p}(t)+m+\frac{\lambda}{2}(\tau(x)+\tau(x+i)),
\qquad H_{even}=A,\ H_{odd}=B.
\]

Indeed, the two outer degrees are `(m+lambda tau(x))/2` and
`(m+lambda tau(x+i))/2`. The usual site weight is the sum of both outside
degrees plus one, so the displayed expression is exact.

Consider any independent set in the full direction link. At each
horizontal site, average its indicator separately over the `2^(m-1)`
even and odd `y` layers. These folded real occupancies lie in `[0,1]` and
obey `z_u+z_v<=1` on all within-layer links by averaging the pointwise
inequalities. For a same-`tau` site, the full link across outer edges is
the outer positive graph if `tau=+1` and its negative graph if `tau=-1`.
That graph is regular bipartite of positive degree, so it has a perfect
matching between the two `y` parity classes. Summing independent-set
inequalities over such a matching proves the cross-layer constraint
`z_(t,even)+z_(t,odd)<=1`. Opposite `tau` signs permit no such cross link.

The fractional stable-set polytope of this bipartite folded graph is
integral. A direct rounding identity suffices: for any feasible `z`, draw
`u` uniformly in `[0,1]`, choose every vertex on the left with `z_v>u`
and every vertex on the right with `z_v>=1-u` (boundary ties have zero
measure). Both endpoints of an edge cannot be chosen. Each site's
selection probability is exactly `z_v`, so `z` is a convex combination of
stable-set indicators. Conversely *every* folded stable set lifts by
using its even/odd choices in all corresponding layers. Folded objective
sums equal full objective sums divided by `2^(m-1)`.

Consequently the exact maximum full cardinality is `2^(m-1) alpha(J_i)`.
At maximum cardinality, every positive-weight term in the rounding
combination is itself a maximum-cardinality stable set, so minimum total
weight at that cardinality scales by the same factor. This proves the
exact fold for the full lexicographic objective. The common additive
`m` per selected site may be dropped from all equal-count comparisons.

## Defect formula for the tested subclass

Now let the outer core be regular, positive, and odd-faced, with
`lambda=sqrt(m)>1`. Write `S={tau=+1}`, `C={tau=-1}`. Assume
`L=A intersect B` has only cross edges between `S,C`, and strict Hall
from `C` to `S`. Then the product is square-free, and every outer
direction is uniquely maximum by the separate product-Hall theorem.
Write `Z` for horizontal edges in neither layer. For an edge of `Z` with
two `C` endpoints, each mixed face contributes the outer sign `sigma` to
`D=empty-opposite`; with two `S` endpoints it contributes `-sigma`.
Opposite endpoints contribute zero. A horizontal edge stored in just one
layer also contributes zero to mixed defect, while common edges have
opposite endpoint signs and always form three-edge mixed faces. The
total outer signed edge sum is `lambda 2^(m-1)`. Hence

\[
D_{product}=2^{m-1}\bigl[D(A)+D(B)
 +\lambda\{e_Z(C)-e_Z(S)\}\bigr].
\]

Only the bracket is needed to test positivity. Full-direction normality
is now decided entirely on the finite horizontal folded graphs.

## Two exact, independent exhaustions when d=3

There are `2,902` square-free edge subsets of Q3. Strict Hall permits
only `|C|<4` (including the vacuous `C=empty` case), giving `93` sign
masks on its eight vertices. Regular positive odd cores can occur only
for `lambda=2,4,8,...` when `m>1`; the dimension restriction and its
attribution are in `../overlap/regular-odd-direction-hall.md`.

It suffices to test `lambda=2,4,8,16,32,64`. For any folded equal-count
direction replacement, the cost change is `b+a lambda`. All slopes are
integers and the nonslope site weights lie between one and five. There
are eight folded vertices, so `|b|<=40`; once `lambda>=64`, its sign is
constant (unless it is identically zero). The scaled defect also has
integer slope and constant term of magnitude at most twelve, with the
same eventual stabilization. Cardinality comparisons are independent of
`lambda`.

The C++ enumeration chooses one representative of each of the 99 Q3
cube-automorphism orbits for the *first layer*, then ranges over every
second layer and every sign mask. This checks `26,718,714` triples;
`64,812` satisfy the required cross-link and strict-Hall conditions.
Exactly 32 have positive defect for at least one tested `lambda`, and
none survives all three folded directional tests. It factors each
eight-site stable-set test into two four-site layer masks.

The Python verifier instead chooses representatives of the **eight
sign-mask orbits**, retains all ordered pairs of layers, and weights by
the sign-mask orbit size. It computes layer defect directly from
`6 - 2e + sum_v binom(deg(v),2)` and enumerates all 256 subsets of each
folded direction, without the C++ mask factorization. Its exact totals
with multiplicities are:

| Case | Number of ordered layer/mask triples |
|---|---:|
| All `2,902^2 * 93` | 783,209,172 |
| Cross-link and strict base Hall | 1,808,361 |
| Positive defect at some admissible `lambda` | 480 |
| Positive and optimal in all horizontal directions | **0** |

The counts with positive defect by `lambda=2,4,8,16,32,64` are
`0,432,480,480,480,480`. Across all 2,352 positive triple/parameter
instances, the independent checker exhibited a legal equal-cardinality
direction replacement of strictly lower weight. No solver bound or
timeout is used in this exclusion. This finite boundary does not supply
an unrestricted global upper bound on forced-site pressure.

Reproduction from the repository run directory:

```text
g++ -std=c++20 -O3 -Wall -Wextra w33-research/geodesics/exhaust_folded_horizontal_q3.cpp -o lean-env/exhaust-folded-q3
lean-env/exhaust-folded-q3
python3 w33-research/geodesics/verify_folded_horizontal_q3.py
```

The outputs are `folded-horizontal-q3-checks.json` and
`folded-horizontal-q3-independent.json`. The two tests ran with GCC
14.2.0 and Python 3.12.16/NumPy 2.3.5 respectively; both exited zero.
The separate 60-second positive-D MILP on unrestricted Q5 with **unique**
directional cardinality optima found no incumbent and timed out; that
bounded search does not prove an exclusion and was not used here.
