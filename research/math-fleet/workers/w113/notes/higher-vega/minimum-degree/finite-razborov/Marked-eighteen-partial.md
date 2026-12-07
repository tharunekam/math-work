# Closed 18/53 degree bound with at most one score-nine row or with a nonconsecutive pair

Take an actual marked triangle-free graph on $n>0$ vertices with minimum degree at least $18n/53$. Use the five score-nine masks in cyclic order $417,834,676,360,720$. A floor-half with at most $n^2/50$ unordered edges exists whenever at most one of the five is occupied, or an opposite pair is occupied. The finite certificates give the stricter constants below. The case in which precisely two consecutive masks are occupied remains open in this calculation.

| Occupied masks, up to the pentagon action | Clipped supply vertices | Exact unordered mixed pairs | Physical energy cap |
|---|---:|---:|---:|
| At most one | 686 | 235,641 | 19999/1000000 |
| Opposite pair with optional intervening mask | 604 | 182,710 | 1999/100000 |
| Spread triple | 202 | 20,503 | 1999/100000 |

The five four-mask incidence inequalities in `marked-families.json` are all strict on an exhibited physical row. At this degree they exclude four or five occupied masks. Thus the table and the consecutive-pair case exhaust the possibilities.

## Capacity polytopes

Use the original marked profile equation and the 104-generator description from the earlier certificates. At this threshold its parameter is $10-29\delta/n=8/53$ for the degree floor. Nonnegative physical supplies impose eleven coordinate half-spaces. Every negative generator violates one of them. Enumerate a vertex in the original generator-coefficient simplex by choosing a supplying negative generator for each independent active physical coordinate and one remaining generator. Cramer's rule gives its positive coefficients. A physical inequality active on a support containing no negative entry is identically zero there and cannot contribute an independent row. This proves the coverage also when two original generators are negative on the same coordinate.

A physical representative of type $m$ can see only masks disjoint from $m$. Sum these degree conditions over the required representatives. When clipping against this one additional half-space, it suffices to keep positive old vertices and crossings of old edges. Two supported points with a combined coefficient support of size $t$ can form an edge only if at least $t-2$ physical coordinate constraints are active at both endpoints. This follows by restricting to their common positive coefficient simplex face, whose dimension is $t-1$. The implementation retains every crossing that passes this necessary condition, including extra crossings when the common rows are dependent. All feasibility tests and intersections use integers.

## Quadratic verification

For each of the ten baseline rotations and orientations, the verifier constructs a feasible half on each retained supply. The selected half is three quarters of the original greedily ordered half and one quarter of a second half ordered by the perturbed incident masses. The listed integer row multiplicities fix a common lottery. Convex combinations of the supply witnesses remain feasible for any physical class mixture. Let $H$ be the integral symmetric matrix for the averaged energy minus its proposed cap, after clearing the positive row and column denominators. It is enough that $x^THx\leq0$ for nonnegative $x$.

Write $H_{ii}=-a$, $H_{jj}=-b$, and $H_{ij}=-p$. When $p>0$ and $p^2\geq ab$, hold $ax_i+px_j$ fixed. The surplus of the chord joining the two axis endpoints over the quadratic at the original vector is $(p^2-ab)x_ix_j/p\geq0$. Any positive value therefore has a witness with at least one of these coordinates removed. A smallest-support positive witness must use only compatible pairs and must contain a positive off-diagonal entry. Coordinates with no positive incident entries can be removed as well.

For each candidate positive entry, the verifier retains its common compatible support. An exact weighted diagonal-dominance inequality disposes of most supports. Its proposed positive integer scale is checked directly against every matrix entry. At a remaining incompatible pair we branch on dropping its first vertex or retaining only its compatible neighbors. On an undecided clique, eliminating a coordinate $t$ of diagonal $-d$ uses
\[
 -d t^2+2t\sum_j H_{ij}x_j\;\leq\; (\sum_j \max(H_{ij},0)x_j)^2/d.
\]
Every retained matrix entry after this operation is rounded **up** by exact integer division, which preserves a sufficient upper bound. If necessary, a positive cone is split along a ray $a e_i+b e_j$ with positive integer coefficients. The children replace $e_i$ or $e_j$ by this ray. They cover the original nonnegative cone. Numerical heuristics select split orders and integer scales. Every sign, acceptance inequality and final square-completion step is checked in integer arithmetic.

The source `QuadraticSupport.lean` states the chord and elimination inequalities with their real-variable hypotheses. Its Lean replay is pending. Run `node verify-jin-eighteen-partial.mjs` for the exact finite certificate. The final physical rounding argument is the same fixed-mass transfer as in the earlier degree bounds.
