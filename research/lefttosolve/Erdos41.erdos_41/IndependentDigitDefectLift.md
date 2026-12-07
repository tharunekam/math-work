# Exact coarse defect skeletons with independent modular marks

W48, Erdos41.erdos_41. Written reduction, not a Lean verdict or root solution. Builds on the no-carry tag idea in UniformHighOrderRepresentation.md and the integral anchor bound in RobustIntegralDefectRank.md (24f941f0c8a609fe2b8c7c7dbbe8188f7d01d230). Unlike the affine-intercept metric modular bounds and bounded-transport results, the marks here are genuinely independent and the labelled coarse physical incidence is exactly recoverable.

## Reversible lift

Suppose a_i is a strictly increasing nonnegative integer B3 row, with repetitions allowed. Fix a prime p, L=6p, and choose arbitrary integers z_i in [0,p-1]. Put b_i=L a_i+z_i. Then b is strictly increasing, B3, and if a_i<=D i^3 (one-based ranks), b_i<=(LD+p-1)i^3. Equality of two new triple sums implies the old integer difference vanishes, since the difference of the two digit sums has magnitude at most 3(p-1)<L. Original B3 then identifies the multisets. The old sites are floor(b_i/L).

For any labelled record family with one fixed sign pattern of k<=3 slots, use its signed multiplicity vectors u. Collapse equal vectors when appropriate. Equality of distinct vectors' old values would imply equality of two k-term positive sums, by moving negatives to the other side. B3 implies B_k by common padding, so such equality is impossible. For two records,

    (u-v)·b = L (u-v)·a + (u-v)·z,
    |(u-v)·z| <= 3(p-1) < L/2.

Here the positive and negative masses of u-v are each at most k. Hence the order of records is unchanged and nearest-integer division of every new difference by L recovers its exact old difference. The graph joining consecutive records at positive gaps <=H is unchanged at the lifted threshold LH+3(p-1): any old gap >=H+1 has new gap >=L(H+1)-3(p-1)>LH+3(p-1). Every exact old gap class h is intrinsically recoverable from the lifted values. This holds on all windows and all same-sign-pattern mixed-rank record families at once, not merely on a single prefix. Comparisons between different net-sign patterns are not claimed.

For physical scale X, the normalized record coordinates u·b/(LX) and u·a/X differ by at most 3(p-1)/(LX). Thus bounded-frequency physical profiles and any uniformly Lipschitz fixed-weight test of finitely many normalized coordinates survive the dilation as X tends to infinity. This does not claim invariance of high frequencies or of finer adaptive graphs.

## Joint conditional entropy

Choose the digits independently and uniformly in F_p. Let M be any matrix of record-difference rows determined from the old row or from the recoverable coarse skeleton, not from individual digits. On n sites its rank over F_p is r. Lifted labels modulo p are exactly Mz, uniform on its image: each image word has p^(n-r) preimages. Thus their conditional entropy is exactly r log p. Any fixed basis of r actual edge rows has mutually independent uniform labels. This includes disjoint-shell block-diagonal matrices, with additive ranks; adding extra cross-shell equations cannot lower the rank.

For a prescribed set P_e of allowed residues for each pivot label the probability of meeting all of them is exactly product_e |P_e|/p. Even if a common palette is chosen after the marks,

    Pr(all pivot labels lie in some palette of size <=K)
        <= binom(p,K) (K/p)^r      (1<=K<p).

Any set of Q allowed full edge-label words has probability at most Q/p^r. A union bound works over a pre-specified family of possible skeletons or pivots. With exp(o(n)) such choices and rank >=c n, the common-palette bound is exponentially small. It does NOT work for unrestricted digit-dependent adaptive selection. For composite alphabet q, the integral anchor theorem gives the separate entropy lower bound (n-b)log q if the edge quotient has b site anchors, since kernel words are determined by their anchor marks; no rational-pivot claim over composite rings is needed.

## Uniformly rich exact macro shifts

Suppose the original row obeys a_i<=D i^3. Fix c,eta in (0,1), prime p and a sufficiently large fixed integer H. For each rank interval I in [1,N] of n>=cN sites, order all unordered triple sums, with repetitions. Join successive sums of gap at most H. Since their total span is at most 3DN^3, the number C of components is <=1+floor(3DN^3/(H+1)). The integral anchor bound gives at most 3+(6C)^(1/3) generators of the quotient of Z^n by the edge lattice. Their reductions generate the quotient over F_p, so the edge rank r_I>=n-3-(6C)^(1/3). Taking H+1>=144D/(c^3 eta^3) and then N large gives r_I>=(1-eta)n uniformly in I.

Partition the edges by their old exact gaps h=1,...,H. The sum of the ranks of the h-class matrices is at least r_I, so some class has rank m>=(1-eta)n/H. Choose a deterministic actual-row basis of each class. Its marks modulo p are independent uniform. For every class basis of size m>=delta N with fixed delta>0, the empirical fraction in any fixed residue j deviates from 1/p by more than N^(-1/4) with probability <=2 exp(-2 delta sqrt(N)) by Hoeffding. There are at most N^2 intervals, H classes and p residues. The union of the failure bounds is summable over N. Borel-Cantelli and a countable intersection over rational c,eta,delta and integer H show that almost surely every large moving interval and every such class is equidistributed on its selected basis, with this quantitative error. The same proof applies to the full graph bases and to any polynomial-size pre-specified family of mixed-rank same-sign skeletons whenever the class rank is >=delta N.

In particular, simultaneously in every sufficiently large I of size >=cN, some single macro gap h has a linearly large independent basis, each of the p residues occurring at least m/(2p) times on it for large N. These are actual lifted integer shifts all inside one band [Lh-3(p-1),Lh+3(p-1)]. Thus that band contains at least p distinct shifts. The h-class is exactly recognizable in the lifted graph. The result does not assert independent labels for nonbasis edges.

For any prescribed collection of disjoint large intervals with the above rank bound, the combined independent basis has entropy at least (1-eta)log(p) times their total number of sites conditional on the entire coarse skeleton. The palette bound holds with this combined rank, even for one common palette chosen after all these labels.

## Consequence and remaining gap

If Erdos41 is false, for every fixed prime p there is an actual bounded-cubic B3 counterexample at a (possibly larger) finite price, with exactly recoverable coarse signed incidence, unchanged normalized physical profiles up to dilation, and the uniform rich-band property across all macroscopic moving intervals. The random construction has high *joint* entropy conditional on the coarse incidence, not just marginal residue balance. This repairs one entropy hypothesis of the integral-defect approach on a different hypothetical counterexample.

But the palette of actual possible shifts in a lifted band has 6(p-1)+1 elements, enough to accommodate p residues, and the cubic price scales with p. No contradiction follows from the earlier anchor-entropy bound or physical principal loss alone. One needs a finer arithmetic restriction that survives the lift, or a bound on the complexity of the finer adaptive skeleton. The full root is not solved. This construction is conditional; it does not create a bounded-cubic B3 row from a non-B3 row.

The native checker verify_independent_digit_defect_lift.py exercises B3 preservation, exact signed-order/difference recovery, graph equality, field image uniformity, component-rank bounds and common palettes. Finite regression is not a proof of the probabilistic infinite assertion or a Lean certificate. Live STATE and the 38-commit inventory following 3297e119ebc597d54148562b6d0aa8bb126e148d were inspected after the transient API 403 recovered. Existing no-carry tags, adaptive spectral thinning, correlated-affine record results, and noisy integral anchor results are distinguished above; this is an extension of their ingredients, not a priority claim. No finite-prefix enumeration repeated.
