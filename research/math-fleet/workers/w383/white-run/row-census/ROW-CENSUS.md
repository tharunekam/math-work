# Bounding the number of black cells in every late singleton row

For P=2^s, put w=2(P+1) and H=sw+2. If
a≥(H+2)4P, the actual single-seed Rule 30 row at age a has at least s black cells.
Equivalently its population W(a) satisfies liminf W(a)/log₂(a) ≥ 1/2.
For example, taking s=floor((log₂ a−2log₂log₂ a)/2) meets the threshold for all sufficiently large a. This controls the spatial row as a whole. A positive density for the temporal center remains open.

Let v_i(a) denote the bit at physical position i−2−a. Then f(j)=v_(j+2)(a) ranges from the left edge. The full tally on 0≤j≤2a is the same W(a) used in the white-run/population inequality. CensusAgreement proves this by reversing the left half of the finite sum. Assume that this full tally is smaller than s. All partial tallies through H are then smaller than s since H≤a.

Induct on i≤H to show that the settled prefix clock p_i never exceeds 2 to the power of the number of true f(j) with j<i. A clock hold costs nothing. At a jump from i to i+1, the established latch theorem gives a permanently black v_(i+2). The next clock has at most doubled twice since i, so p_(i+2)≤4P. The established prefix transient bound settles that black bit by (i+2)p_(i+2)≤a. Thus f(i) is true and pays exactly for the doubling. In particular p_H≤P.

The first H sites are already periodic with p_H. No block of 2(p_H+1) consecutive white cells can occur within the usable part of this settled prefix. That is no_periodic_patch against the spatially and temporally zero Rule 30 background of period one. Each disjoint block [kw,(k+1)w−1] for k<s therefore contains a black cell, giving at least s in total and contradicting the assumption. The two extra sites in H allow the neighboring moving-frame pair used by no_periodic_patch.

The qualitative divergence of spatial population is already implied by the sponsor archive's Lemma B2 on infinitely many eventually black left diagonals. The present derivation gives an explicit uniform age threshold. Wolfram's 2002 NKS note (p. 871) discusses left-edge period doubling; period and latch lemmas are credited in the previously accepted W383 sources. No priority claim is made for the quantitative estimate. This milestone is research toward the cash root; a nonzero temporal center density and the exact value 1/2 both require further work.
