# Directional pressure localizes to cardinality-forced sites

Fix a square-free cube graph that is maximum by edge count, then minimum
by degree energy, under replacement of any one full coordinate direction.
This is local directional optimality only. Write `L_i` for the bipartite
site link for direction `i`, `S_i` for the chosen independent set, and
`w_i(t)` for the outside-degree sum of the two endpoints plus one. Write
`sigma_i=+1` on `S_i` and `-1` elsewhere. For a set of sites `B`, define

\[
Q_i(B)=\sum_{t\in B}\sigma_i(t)(w_i(t)-n).
\]

The known count identity is `sum_i Q_i(all sites)=4D`, with
`D=empty_faces-opposite_two_edge_faces`. Individual direction pressures
can be positive under both full-direction and single-star optimality.
This note separates an aggregate nonpositive contribution without
assuming nonpositivity in every direction.

## Forced and optional sites

Call a site *forced* if its selected/omitted status is the same in every
maximum-**cardinality** independent set of `L_i`; write `F_i` for these
sites and `U_i` for the other, optional sites. One must consider every
cardinality optimum, before imposing the minimum-energy tie-breaker.

Fix any maximum matching of `L_i`. By the bipartite matching/cover
theorem, every maximum-cardinality independent set contains every
unmatched site and exactly one endpoint of each matched edge. It follows
that `U_i` is a union of matched pairs. Each connected component `C` of
the induced optional link has equally many even and odd sites, and the
current set selects half the sites in that component.

No optional site is adjacent to a forced-retained site: such adjacency
would force the optional site to be omitted in every optimum. Therefore
one may replace the selected sites in any one optional component `C`
by **either side of its site-parity bipartition**, keeping all other
choices fixed. Both replacements are legal and preserve maximum
cardinality. Let `W_0(C),W_1(C)` denote the two total site weights and
`W_S(C)` the current selected weight. Energy optimality implies

\[
g_C=\min(W_0(C),W_1(C))-W_S(C)\ge0.
\]

Because exactly half of `C` is selected, its centered `-n` term cancels.
The following is consequently an **exact** decomposition:

\[
Q_i(C)=2W_S(C)-W_0(C)-W_1(C)
      =-|W_0(C)-W_1(C)|-2g_C.
\]

Summing gives

\[
\boxed{4D=\sum_i Q_i(F_i)-
 \sum_i\sum_{C\subset U_i}\bigl(|W_0(C)-W_1(C)|+2g_C\bigr).}
\]

The inner sum runs over optional connected components. In particular,
positive total defect is possible only if the forced-site pressure is
positive and exceeds all optional penalties. If a direction has exactly
half its sites retained, both full site parities are maximum independent
sets, so it has **no** forced sites. Conversely any cardinality surplus
leaves unmatched, hence forced-retained, sites. The present decomposition
also applies when a single connected link mixes forced and optional
sites. It is therefore finer than dividing whole links or whole link
components according to their cardinality surplus.

## Independent exact checks

`check_forced_direction_pressure.py` rebuilds every site link and weight
from the frozen graph edge lists. It tests the opposite status of each
site by a fresh maximum-matching computation, then checks the two legal
parity switches separately in every optional connected component. The
receipt is `forced-direction-pressure-checks.json`. The rightmost column
below drops only the nonpositive `-2g_C` terms.

| Graph | `4D` | Total forced pressure | Total optional pressure | Forced minus parity gaps |
|---|---:|---:|---:|---:|
| Q5 joint-normal graph with positive `Q_0` | -8 | -6 | -2 | -8 |
| Direction-normalized Q6, 124 edges | -36 | -25 | -11 | -34 |
| Direction-normalized Q6, 126 edges | -8 | -6 | -2 | -8 |
| Q8, 682-edge odd reference | 0 | 0 | 0 | 0 |

In the positive direction of each Q5 and Q6 example, every site is
cardinality-forced; the positive value therefore cannot be discarded by
the optional-component argument. In the Q8 reference every site of every
direction is already forced by cardinality alone. The residual-network
diagnostic for weighted **lexicographic** uniqueness is a related but
different computation.

This provides no general bound on the aggregate forced contribution.
No claim of `D<=0`, subquadratic defect, or an unrestricted Erdős 86
solution follows from this localization alone.
