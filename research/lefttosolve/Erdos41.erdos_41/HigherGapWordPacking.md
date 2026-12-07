# Polynomial gap-word complexity at every order h≥4

Let A be a nonempty ordinary B_h set of nonnegative integers, h≥4 fixed, let D⁺ be its positive differences, and let m=m_A(L) be the maximum number of its vertices in L consecutive integer positions. For all L≥1 the total number P_D(L) of binary words of length L in the entire positive difference indicator satisfies

    P_D(L) ≤ C_h ( L + L² / m^(h−4) ).                          (1)

The same holds for signed differences, including either convention at zero. Consequently each infinite B₅ row already gives o(L²), in contrast to B₄. At any critical scale with m≥c L^(1/h), (1) gives O_(h,c)(L^(1+4/h)). For every fixed h≥4, there is a single infinite genuine integer B_h row with positive upper h-critical density which realizes P_D(L)≥c_h L^(1+4/h) at infinitely many such L, extending any given finite prefix. Thus the physical upper exponent in this statement is sharp for every h. These lower examples concern the full language, including transient words.

## An arbitrary-order finite budget

For k=h−4, let F be a densest width-L set of m sites. Choose one reduced representation for each nonzero d∈(2A−2A)∩[1,L]: cancel common entries of the two unordered pairs. Both sides then have equal length j∈{1,2} and disjoint supports. For j=1 as well as j=2, append k distinct sites of F to the positive side, avoiding the at most two negative sites. There are at least binom(m−2,k) choices when m≥k+2, and by convention one choice for k=0. The output is the actual integer d plus the sum of the k anchor sites; all these integers lie in an interval of at most (k+1)L positions, independently of the translation of F.

Each output permits at most C_h choices of original displacement and anchor set. Indeed equating any two complete signed records gives an equality of at most 2+2+k=h summands on each side. The lengths of these two sums agree, even if the two j's differ; fill to h with one fixed site of A if needed. B_h uniqueness and disjoint positive/negative supports give equality of the respective positive and negative multisets. At most binom(k+2,k) ways of designating the anchor occurrences in the positive multiset remain. Hence

    |(2A−2A)∩[1,L]| ≤ C_h L / max(1,m)^k.

Here small m≤2k+4 uses the trivial bound L after enlarging C_h; otherwise binom(m−2,k)≥c_h m^k. The argument works in any interval of L consecutive positive labels.

Now a gap word containing two occupied positions at nonnative separation d has at most four candidate label pairs at that d, by the B₄ cancellation in [GapWordPacking.md](GapWordPacking.md). Such a d is in 2A−2A, giving at most 4L|(2A−2A)∩[1,L]| starts. All other words away from zero have their edges in a common star and equal a ±A-word. A-words with at least two hits have at most L|D⁺∩[1,L]| candidate starts by Sidon; the remaining patterns and any zero-crossing intervals cost O(L). Use D⁺⊂2A−2A. This proves (1).

## One sharp ordinary row, using quartic factors

Fix a nonempty finite old B_h row F. Choose a prime p>h far exceeding all previous coordinates and protected lengths. For a vector v∈F_p^h encode

    E(v)=Σ_(j=1)^h b^(h−j) [v_j]_p,     b=20hp,

putting the linear moment at the highest digit and the hth moment at the lowest. Here [·]_p is the least nonnegative integer. Put H=2pb^(h−1), so E(v)<H. Choose tags T=10hH and U=10hT, with L=3U. Take the p genuine new sites

    T+E(x,x²,…,x^h),     x∈F_p.

As in the prime graft, unequal fresh counts separate by T. Genuine old sites use only the lowest digit since they are below p. If an old term occurs in a comparison, at most h−1 field singletons need to be recovered from the first h−1 moments; if none occurs, use all h. Newton's identities over F_p recover their multiset, and the original B_h property resolves the old terms. Thus this is a true B_h extension. Its newly introduced gaps exceed all earlier protected lengths by taking p large, since consecutive high coordinates differ by at least b^(h−1) and all lower coordinate ranges together have width <2pb^(h−2).

For each monic irreducible quartic P over F_p, let v(P) have jth component the sum of jth powers of its four roots in F_(p⁴), for 1≤j≤h. These moments lie in F_p by conjugacy, and the first four moments distinguish the polynomials by Newton. There are (p⁴−p²)/4 such irreducible quartics: the elements of F_(p⁴) outside its quadratic subfield form Frobenius orbits of size four. Set

    d_P= U+E(v(P)) ∈ [L/4,L/2].

For each P adjoin four distant sites from fresh independent integer parameters

    b_(P,1), b_(P,1)+x_P, b_(P,2), b_(P,2)+x_P+d_P.

To check every symbolic h-sum collision, matching the two base counts and the x_P-count at each P leaves a signed high-switch number k_P. Each side uses at least 2Σ|k_P| of these gadget terms. Their residual numerical contribution is Σ k_P d_P. The rest of the terms come from F and the new moment sites; their total counts on both sides agree. The marker U forces Σ k_P=0: all other marker and digit contributions to that comparison have total difference of absolute value <U. Indeed the magnitude is at most hT+2hH+hp for fixed h with the choices above. Thus if s=Σ_(k_P>0) k_P, the two sides spent at least 4s gadget terms, leaving ≤h−4s nongadget terms apiece. The remaining tag T similarly forces equal numbers of new genuine chart sites; the digit contributions differ by less than T. After subtracting these matched tags, move the quartic terms to their respective positive sides. Each side is composed of s quartic digit vectors (with multiplicity), an equal number t≤h−4s of singleton moment vectors, and the same number of actual old sites.

All digit comparisons are now carry-free, since the number of nonnegative digit terms per side is at most h, each digit below p. If the old count is zero, the first h moments compare multisets of 4s+t≤h scalar roots. With any old term, 4s+t≤h−1 so the first h−1 moments suffice and the old terms affect only the last digit. Newton's identities over the common extension determine the two full root multisets. An irreducible quartic orbit is disjoint from every singleton in F_p and from every other quartic orbit. Thus all k_P vanish. The gadget site multiplicities now match exactly by their independent base counts and high counts, and B_h of the preceding row finishes. Every candidate nonsymbolic equality defines a proper affine hyperplane in the finitely many independent parameters. Integer choices outside their union exist arbitrarily far beyond the prefix, for example by substituting distinct high powers of a sufficiently large base.

At a prescribed difference label x_P the only signed difference forms identically equal to x_P+u for |u|≤2L are the two designated pairs at u=0,d_P, because every other inter-base term depends on an independent base variable. Exclude the corresponding finitely many unwanted hyperplanes as well. All new gaps and all new sites may lie above all previous protected windows. Each P now gives L−d_P two-hit words whose ones have separation d_P. Different P give different d_P and hence different words. Later stages choose new physical gaps larger than the right endpoint of every such window; thus all these word occurrences retain the full prescribed pattern. The old genuine moment stage lies entirely below L, contributes p sites there, and all subsequent gadget coordinates exceed L. Hence along these scales A([0,L])≳p, L≍_h p^h, and P_D(L)≳L p⁴. Iterating proves the sharpness assertion with a single infinite integer B_h row. No uniform lower critical growth across the intervening scales is asserted.

[Finite moment/factor audit](verify_quartic_gap_palette.py) · [Results](receipts/quartic-gap-palette.json)
