# Explicit height bound for dependent points from one shifted column

Fix k≥2 distinct positive integers c_i and put A=max_i c_i. Suppose all x_i>0 are rational with x_i³=c_i³+Δ for one nonzero rational Δ. Write x_i=N_i/B in common reduced denominator. Every x_i individually has denominator B: if a prime occurs in one denominator then its negative valuation in x_i³ is unchanged by adding any integer difference c_j³−c_i³. Put M=max(B,N₁,…,N_k). Regard the pairs (x_i,c_i) as points P_i on E_Δ, the Fermat difference curve. If k=3 and the three P_i are linearly dependent, then

    M ≤ 2^16 · 6 A² · [2A(A+1)]³.

The gap class, absolute magnitude and denominators are free. More generally the rank is k if

    log₂ M > k C+(k−1)J/2,
    C=log₂(2A(A+1))+4,    J=log₂(6A²)+4.

Thus all dependent positive shifts for a fixed integer column are effectively computable even for unknown cube classes and groups of unbounded ambient rank. The proof uses only the rational points of the given shift.

## A height with a uniform error

Use Y²=X³−432Δ² and w=Y/(36Δ). At the Fermat pair (u,l) this is (u+l)/(u−l). The height h on P¹ is log₂ of its primitive projective maximum, with h(∞)=0. Doubling in the short model gives the rational Lattès map

    [V:W] ↦ [V⁴−6V²W²−3W⁴ : 8V³W].

For coprime integers V,W the common factor is at most 24. At a prime of W the first coordinate is a unit. If an odd prime divides V and the numerator, it is 3 and the numerator has exact 3-order one. At 2 a nonunit gcd requires both V,W odd, when the denominator has 2-order three. These estimates include V=0 or W=0 by direct evaluation. Before cancellation the maximum lies between H⁴/32 and 10H⁴ for H=max(|V|,|W|). If |V|≥4|W| the first coordinate supplies the lower bound; it does also for |W|≥4|V|. Otherwise use 8|V|³|W|. Hence |h(w(2P))−4h(w(P))|≤log₂(768).

The limit H(P)=lim 4^(−n)h(w([2^n]P)) differs from h(w(P)) by less than four bits. It is a positive multiple of the Néron–Tate quadratic form: w has polar divisor 3[O], or compare 2h(Y) and 3h(X) on this fixed model and use the usual x-coordinate definition. This comparison only identifies the limit, so no Δ-dependent constant enters its four-bit error.

## Two quadratic formulas

Use two indices with x³−a³=y³−b³=Δ, and a,b the corresponding fixed distinct positive roots. P=(x,a), Q=(y,b) on E_Δ. If U/L=N/D represents either P+Q or P−Q, its w ordinate is (N+D)/(N−D). The following pairs are valid.

| Point | N | D |
|---|---|---|
| P+Q | a²y−b²x | bx²−ay² |
| P−Q | a²y²+abx²+b²xy | a²xy+aby²+b²x² |

Substitution in the short-Weierstrass chord law proves both identities modulo x³−y³=a³−b³. verify.gp checks both generically with independent symbolic a,b. One can obtain the first directly from the homogeneous Fermat addition formula, and the second by reducing the ratio (a²b+xy²)/(ab²+x²y) to quadrics using that cubic relation. For positive arguments the second pair has both entries positive. A common zero of the first would give (a/b)³=1, impossible. The Weierstrass abscissas in the chord computation cannot agree here: equal differences x−a=y−b would force x=a,y=b by strict increase of the cubic difference at positive roots, contrary to Δ≠0.

After homogenizing in (N_x,N_y,B), the absolute coefficient sums of either N+D or N−D are at most 6A². Therefore H(P±Q)≤2log₂ M+J. This upper bound permits cancellation and poles. It requires no resultant or denominator lower bound for the two conics.

For a diagonal term the numerator and denominator of w(P_i) are N_i±c_iB before cancellation, with gcd≤2c_i. We have N_j≤N_i+AB since x_j³−x_i³≤A³ and (x_i+A)³≥x_i³+A³. Thus max(B,N_i)≥M/(A+1), giving H(P_i)≥log₂ M−C. The quadratic pairing now satisfies

    2|⟨P_i,P_j⟩| = max(H(P_i+P_j),H(P_i−P_j))−H(P_i)−H(P_j) ≤ J+2C.

Strict diagonal dominance gives the asserted rank. Taking k=3 and exponentiating its contrapositive gives the displayed multiplicative height bound.

## Consequences for three numerical sources

**Picard t=15.** Applying the height bound to the two old columns gives maximum heights of 265 and 267 bits respectively. Every prospective new third column has log₂ B>8689008553833264266683747004077076 by the earlier independently certified denominator theorem in ../w14_t15/positive_strip.md. It follows that in every such completion the three pairs in each new parallel gap generate a subgroup of rank three.

**Picard t=2.** The analogous upper bound in either direction is at most 168 bits. On the fixed opposite curve of rows 2,3 take the complete rank-two basis from ../w14_cubic_trace/after10/picard_numerical.md. A new parallel column pairs those two entries into R on this curve, with h(w(R))≤log₂(2M) because the entries have the same denominator. Hence H(R)<173 bits if either new triple is dependent. Using the ordinate heights of 8G,8H,8(G+H) and the uniform four-bit error yields the diagonal lower bounds 581/32 and 585/32 and absolute off-diagonal upper bound 99/128. The least eigenvalue is at least 2225/128. In the full rank-two basis m²+n²≤9. Exact rational addition and the third cube test at all 28 nonzero pairs give precisely the two old positive columns. Consequently both new triples also have rank three in every full t=2 completion.

**The saturated rank-eleven by rank-two rectangle.** This is the distinct pair of zero-based native positive rows 2 and 11 in ../w14_constructive/rank11/rank-thirteen.md. For each of the 19,026 other positive native rows in their height-100 set, clear the denominators of all six known roots and form A. The largest resulting bit length of A is 266, and the maximum uniform M cap from either old column is 2,143 bits. The full transverse rank-two basis in their perp_rank2.tsv has canonical least eigenvalue at least 9899/128 from the same three eighth-multiple computations. A candidate dependent triple therefore requires m²+n²≤floor(2148·128/9899)=27 on the transverse group. The archived exact 62-prime sieve has already excluded every new corner in the much larger ±400 box on precisely these rows. Thus any completion on any of the 19,026 specified strips has rank-three subgroups on both new parallel gaps, allowing all heights in the new gaps. The finite choice of the old third row remains part of this conclusion. The height-100 file hash in rank13_rows.log identifies the data used.

The two further cutoff numbers printed for the three shortest rank-eleven rows and Picard t=27 give necessary height bounds for dependent shifts. All cyclic shifts there are separately excluded by ../w14_fixed_columns/fixed_columns.md. No complete opposite basis has been established here for these two particular three-row configurations, so rank three for them is not asserted.

Use the archived PARI runtime for verify.gp, t2_entry.gp and rank13_gram.gp. Run thresholds.py, and run rank13_rows.py on the native fermat100.points file regenerated by the rank-eleven source. The generic conic derivation for the difference sign can also be reproduced with conics.py.
