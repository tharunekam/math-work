# The first changing right coordinate

Let D_j(t) denote the bit j cells inward from the right boundary of the true single black seed at age t. Write e(p) for the first j with D_j(p) different from D_j(0). The seed and its two support endpoints give 1 ≤ e(p) ≤ 2p for p>0. The preceding coordinates repeat at lag p for every time. The bit in column e(p) flips at every such lag. These statements follow because the moving recurrence is triangular:

    D_(j+2)(t+1) = D_(j+2)(t) XOR (D_(j+1)(t) OR D_j(t)).

The underlying right-edge isometry and embedded odometer are prior results. The Wolfram Institute Rule30PrizeKit formalizes them in `equivalents/Rule30Equivalents/Odometer.lean`, Git blob `7d4b976641c564e79e53c3c0ef74076e572a3b20`. Its `agree_G_iff` and `G_row` are the existing source for preservation of the first changing coordinate. The catalog credits Coven, Pivato and Yassawi, *Prevalence of Odometers in Cellular Automata*, arXiv:math/0511030. The bounded witness and the coordinate law below are consequences in the W383 physical-coordinate convention. No novelty claim is made for the odometer.

For P=2^r set e_r=e(P). The sequence of indices is strictly increasing. Column e_r flips after P steps and repeats after 2P. In any 2^r consecutive ages the vector of columns e_0 through e_(r−1) takes every binary pattern once. To see this, the two halves of a block have identical lower coordinate patterns and opposite highest coordinate bits. Induct on the highest coordinate. This gives exact joint half-frequencies for the fixed right-moving columns; the center reads the time-dependent spatial index j=t.

## The first derivative and the next unit jump

Write δ_p D_j(t)=D_j(t+p) XOR D_j(t). At j=e(p), subtract the two triangular updates to obtain

    δ_p D_(j+1)(t+1) = δ_p D_(j+1)(t) XOR NOT D_(j−1)(t).

The source bit in column j flips while the second predecessor is the same. The OR gate sees this flip exactly when the second predecessor is white. Summing over p updates gives precisely δ_(2p) D_(j+1)(t), equal to the parity of whites in D_(j−1) over these p ages. Hence e(2p)=e(p)+1 exactly when that white count is odd. If p is even and e(2p)=e(p)+1, a consecutive unit step at 4p is impossible: its relevant predecessor is D_e(p), which has exactly p white sites in its full 2p cycle.

The generic three-lemma lag derivative is kernel-verified in pinned Lean 4.33.1, source SHA256 ae8ee205f4ffccd91f5b2b61f7891585ab4b07a55126a38ee4b0f517d4bb47f6. The first-coordinate and joint-uniformity bindings have separate candidates. The scalar parity identity alone is not a statement about center density.

## A bound anchored at an actual unit jump

Suppose e_(r+1)=e_r+1. For every integer 0≤u<2^r,

    e_(r+1+u) ≥ e_(r+1)+2u.

Use the mod-two Newton basis B_i(t)=1 when all bits of i occur in t. The low P rows of its evaluation matrix are unit triangular in i. Every P-periodic function therefore has a Newton expansion of degree at most P−1. A function f that flips after P=2^r can be written as bit r of t XOR a P-periodic function. Its degree is exactly P, since every expansion of degree below P is P-periodic.

At the assumed adjacent pair the two actual degrees are P and 2P. If a neighboring pair has upper degrees (H−d,H), H a power of two and 2≤d≤H, then disjunction followed by integration bounds the next degree by 2H−d+1. Indeed, indices i<H and j<H have bitwise OR below H, while H OR i ≤2H−d when i≤H−d. The following degree is at most 2H, since both preceding upper bounds are below 2H. Thus each two-cell step changes the pair parameters (H,d) to (2H,d−1). Start with (2P,P). For u<P the penultimate upper degree is strictly below 2^(r+1+u), so that location cannot be the first discrepancy at the new scale. Strict increase of e_r then gives the stated spatial bound by induction. A second unit increase before P subsequent scales therefore requires an intervening spatial increment larger than two.

The new inequality has received an independent mathematical review. It refines W383's earlier global Newton envelope by anchoring it at an observed unit jump. A direct packed-row computation checked all tested implications through r=25 and reproduced e_r=1,3,4,6,7,9,15,16,24,25,27,29,34,36,37,39,41,43,48,49,51,54,55,58,60,63. In particular e_8=24 and e_9=25, giving e_r≥2r+7 throughout 9≤r≤264 by the proved paper inequality and this finite input. The numerical trace is not a kernel certificate for the seed observations. The current Lean scaffolding and exact original axiom receipts are labeled separately.

Sources: https://arxiv.org/abs/math/0511030 and https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Odometer.lean .
