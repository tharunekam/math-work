# Directional influence, unate indicators, and common facet edges

Let H⊂Q_n be C4-free, n≥2. Let f_i(x)∈{0,1} indicate the retained
i-edge at x, so f_i ignores x_i. Put p_i=E f_i, ρ=(Σ_i p_i)/n,
D(x)=Σ_i f_i(x), and I_ij=P(f_i(x)≠f_i(x+e_j)) for i≠j. All vertex
expectations are uniform.

## Square-freeness forces directional changes

If f_i(x)=f_j(x)=1 then a parallel opposite edge of their face must
be closed. The probability of an open-to-closed change on a j-flip
equals I_ij/2 by uniformity and the involution x↦x+e_j. Therefore

    I_ij+I_ji ≥ 2 E[f_i f_j] ≥ 2(p_i+p_j−1).

Summing the stronger middle expression gives

    Σ_(i≠j) I_ij ≥ E[D(D−1)] = n²ρ²−nρ+Var D.                              (1)

This also follows by averaging the pointwise sensitivity inequality
in OPEN_CYLINDER_PRUNING_AND_MAJORITY_GAUGE.md.

The exact slack on the left of (1) is
Σ_(i<j) [P₁(i,j)+(3/2)P₂,adj(i,j)]. Here a type probability samples
a uniform ij face. On an empty, singleton, adjacent-two, opposite-two,
or three-edge face respectively, I_ij+I_ji−2E[f_i f_j] contributes
0, 1, 3/2, 0, or 0 after averaging over its four roots.

## Exact finite bounds for unate direction indicators

Suppose each f_i is unate on its n−1 transverse bits. Each indicator may
choose its own increasing or decreasing polarity separately on every bit.
After orienting the fair signs X_j=±1 by these polarities, put
L_i=Σ_(j≠i) X_j. Conditioning on the two values of bit j and using
monotonicity gives I_ij=2 E[f_i X_j]. Hence the total influence of f_i
equals 2 E[f_i L_i]. Every L_i has the law of the sum L of d=n−1
independent fair signs, although the rows need not be independent.

For every real z, f_i L_i≤z f_i+(L_i−z)_+. Thus the following
binomial-tail bound holds with exact finite constants:

    n²ρ²−nρ+Var D ≤ 2n inf_z (ρz + T_d(z)),
    T_d(z)=2^(−d) Σ_(r=0)^d binom(d,r)(2r−d−z)_+.                         (2)

The expression inside the infimum is the exact one-row upper bound
at fixed mean ρ if fractional indicators on a threshold tie are allowed.
Choosing z=0 gives the simpler bound with right side n E|L|, where
E|L|=d 2^(1−d) binom(d−1,⌊(d−1)/2⌋).

For a dimension-dependent rate, condition on f_i=1. If 0<p_i<1,
Jensen and E exp(uL_i)=(cosh u)^d≤exp(du²/2) imply
E[L_i|f_i=1]≤du/2+log(1/p_i)/u for u>0. Minimize in u to obtain
E[f_i L_i]≤p_i√(2d log(1/p_i)). This includes p_i=0 and 1 by continuity.
Weighted Cauchy–Schwarz and concavity of −p log p give
Σ_i p_i√(log(1/p_i))≤nρ√(log(1/ρ)). From (1), whenever ρ>0,

    nρ−1 ≤ 2√(2(n−1) log(1/ρ)).                                            (3)

In particular the entire class satisfies ρ=O(√(log n/n))→0.
This bound applies even when different f_i require incompatible
orientations of the same bit. No sharp order for this class is claimed.

There is a robust consequence for any H. If g_i is an arbitrary unate
approximation to f_i on its transverse cube with disagreement probability
ε_i, each individual influence can increase by at most 2ε_i when passing
from g_i to f_i. This follows by testing disagreement at both endpoints
of the same j-edge. Every unate g_i has total influence at most E|L|.
Thus for ε̄=(Σ_i ε_i)/n,

    ε̄ ≥ [nρ²−ρ+Var(D)/n−E|L|]/[2(n−1)].                                   (4)

In particular any sequence with density tending to one half has
liminf ε̄≥1/8. This concerns the average uniform-disagreement distance
to independently chosen unate indicators and requires no global optimality.

## A two-step refinement for common horizontal edges

Take an arbitrary T≅Q_m, m=d+1 and d≥2, in a C4-free graph. Split T
into two d-facets along one direction. On their common set of N=2^d
sites let C be the closed vertical sites, α=|C|/N, and K the intersection
of their two horizontal graphs. Every K-edge touches C, because two open
vertical sites together with a common horizontal edge would fill a square.

At a site y put a_y=|N_Q(y)∩C| and b_y=|N_K(y)∩C|. Each pair of C-sites
at transverse distance two has exactly two common ambient neighbors and
at most one K-common neighbor. No other distinct pair has a common
neighbor. Consequently Σ_y binom(b_y,2)≤½ Σ_y binom(a_y,2). For each y,
binom(a_y,2)−binom(b_y,2)≤(d−1)(a_y−b_y). Since Σ_y a_y=Ndα and
the average of a_y² is at least (dα)², this gives

    e(K)/N ≤ (Σ_y b_y)/N ≤ dα − [dα(dα−1)]_+ / [4(d−1)].                    (5)

The first inequality allows an edge with both ends in C to be counted
twice. The two horizontal edge counts add to at most dN/2+e(K), and
there are (1−α)N vertical edges. Hence

    m(ρ_H(T)−1/2) ≤ (d−1)α+1/2 − [dα(dα−1)]_+ / [4(d−1)],
    ρ_H(T) ≤ 1/2+α−α²/4+1/(2m).                                            (6)

For the second inequality one can drop the positive-part operation.
After subtracting m(α−α²/4), the right side in the first line becomes
1/2−2α+(dα−α²)/(4(d−1)), at most 1/2. If H is a global maximum and
T has codimension k, the pointwise deficit bound in
POINTWISE_SUBCUBE_REPLACEMENT.md gives

    ρ_m−1/2 ≤ α−α²/4+(k+1/2)/m.                                              (7)

Here ρ_m denotes the m-dimensional extremal density. This restricts
directional marginals inside every nearly full-dimensional face of a
hypothetical fixed-gap extremizer. It gives no unrestricted proof that
the limiting density equals one half.
