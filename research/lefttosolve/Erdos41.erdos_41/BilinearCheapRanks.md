# How frequently can a bilinear flag have small excess?

Let V_j be any nested flag of dimension j and B be a bilinear map satisfying B(x,y)≠0 when x,y≠0. Write W_j=span B(V_j,V_j), w_j=dim W_j and e_j=w_j−j. Fields may be finite or infinite.

## A two-endpoint constraint

For n=m+r>w_m, choose a subspace H of W_n containing W_m with dim H=n−1. This is possible since w_m<n≤w_n. Its codimension in W_n is e_n+1. For a complement basis u₁,…,u_r of V_m in V_n, the map

    v ↦ (B(u_j,v) mod H)_(1≤j≤r),    v ∈ V_m,

is injective. Otherwise a nonzero v would send all of V_n into H under the injective map B(·,v), contrary to dim H=n−1. Consequently

    m ≤ (n−m)(e_n+1)      whenever n>m+e_m.                 (1)

Equivalently, a bounded-excess rank m is followed by a forbidden interval for bounded-excess ranks. If e_m,e_n≤E and m<n, either n−m≤E or n−m≥m/(E+1). This is stronger than testing only the first rank outside the old image span.

For completeness there is a second rank bound. For every nonzero v∈V_m, the map u↦B(u,v) modulo W_m, on V_n/V_m, has rank at least n−w_m=r−e_m. Restrict its domain to any (e_m+1)-dimensional subspace; it cannot vanish there since its full kernel has dimension at most e_m. The restricted maps therefore encode v injectively, giving m≤(e_m+1)(w_n−w_m). Together these are the two rectangular projections of the same space of matrices with a minimum-rank constraint.

## Counting the inexpensive ranks

Fix M≥1. Among ranks j∈[M,2M] with e_j≤E choose the least, place it and the following E positions in a cluster, and repeat on the surviving ranks. Each cluster contains at most E+1 ranks. Consecutive cluster leaders differ by at least M/(E+1) by (1). The total distance across this octave is at most M, so there are at most E+2 clusters. Hence

    #{j∈[M,2M]: e_j≤E} ≤ (E+1)(E+2).                       (2)

Thus for each fixed E the number of such ranks through N is O_E(log(2N)). For E=0 this order is attained by field multiplication in a tower of quadratic extensions: take a flag containing the whole nested fields at ranks 1,2,4,…; there w_j=j. In particular even perfect levels need not disappear entirely.

For any fixed 0<δ<1/2 the number of j∈[M,2M] with e_j≤M^(1/2−δ) is O(M^(1−2δ)). More quantitatively, replacing the threshold by ε√M gives an upper asymptotic density of at most ε² within a single octave. These estimates apply without requiring monotonicity of the excess itself.

## Consequence for an integer chart

For the split cubic graph in QuadraticCubicFlagObstruction.md with prime p and radix b≥p, the number of coordinate dimensions at rank j is S_j≥3j+e_j. Retention above 3/p preserves the full span. If the retained parameters through V_j give exactly the first n_j integer sites, then

    a_(n_j) / n_j³ ≥ p^(e_j−1).

Every fixed cubic price can therefore hold at only O(log N) of the first N flag levels. In a late octave of parameter dimensions all but O(M^(1−2δ)) levels have rank price at least p^(M^(1/2−δ)−1). This is a density statement on the flag dimensions, not on all physical integers or all intermediate site ranks.

The quotient and rank arguments are written proofs. BilinearReturnSpacing.lean independently checks the order and spacing inference from the padded-image inequality as well as the exact telescoping estimate for cluster leaders. The unrestricted integer problem is open.
