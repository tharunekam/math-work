# Positive even valuations decode radial types; fixed-mismatch transport

Research only. This strengthens SIMPLEX-ANCHOR.md in the same disjoint continuation. The previous shared-anchor restriction is unnecessary for the same-type theorem.

## Arbitrary overlapping radial types, arbitrary angular quotas

Use a finite set P of distinct odd split primes and fixed Gaussian factors pi with odd real and even imaginary part. A radial type F is an arbitrary subset of P. In every full slot p in F the Gaussian factor is p, and in every other slot it is pi or conjugate(pi); allow arbitrary sign masks per radial type, including different masks in the two colors. Define A from (z-1)/2 and B from (-w-1)/2. No repeated-column or one-full-per-row restriction in this first theorem. Group the sets by their full masks and let a_F,b_F be actual point cardinalities. Only include nonempty groups.

Theorem: for ANY mixed edge with the SAME full mask F at both endpoints, its positive integer label d=N(z+w)/4 determines F by

    p in F iff ord_p(d) is positive and even.

Proof: factor z=UV and w=U conjugate(V), putting all full slots and all agreeing active slots in U, and the differing active slots in V. The residual is exactly Re(V)^2, since V+conj(V)=2Re(V). Hence d=N(U)*Re(V)^2. This residual is nonzero: if V and -conj(V) were equal, the Gaussian prime exponent words would be identical, impossible if any differing active slot is present; if none, V=1. For full slots ord_p(N(U))=2, so valuation of d is positive even. For agreeing active slots ord_p(N(U))=1, so it is positive odd. For opposing active slots the two conjugate component residues of z+w are both nonzero mod p, so valuation is zero. This proves the decoder without any assumption on sign quotas, radius, prime size or multiplicity.

For each shared full mask F, fix one pin from the smaller color group. Its distances to the larger color group are all distinct: actual prime support determines the sign agreement at every active prime, and hence the opposite Gaussian product. (Signs at full slots do not change the point.) Distinct F give disjoint sets of attained labels by the valuation decoder. Consequently

    K >= sum_(F in T_A intersect T_B) max(a_F,b_F).

In particular any antipodal copy of an arbitrary signed Gaussian-product mask has K>=n, including arbitrarily correlated type-dependent signs and no common angular anchor at all. More generally, same-type overlap of positive-proportion point mass rules out the root asymptotic. This is an unconditional theorem about actual labels, not a count of necessary residues. It does not cover absent primes, other exponents, non-antipodal centers, or largely disjoint radial type families. For the binary radial row construction, merely taking distinct angular cosets per type cannot remove this obstruction.

## Fixed signed mismatch signature

Return to repeated-column angular words, with each column having a slot active at BOTH endpoints of every considered type pair (for the binary rows, require a row where the column is not one of the two possible full choices). Fix the signed mismatch signature (M_A,M_B), where M_A=F_A minus F_B and M_B=F_B minus F_A, and a fixed A-side angular anchor s0. For each paired type (F_A,F_B) having this signature and containing the anchor in the A mask, select the actual edge from that anchor to every B point of that paired type. The selected labels are all distinct across pairs and B points.

Proof: actual support determines the differing column set D because every column has a common active slot: a differing column contains a nondividing prime, an agreeing one does not. The anchor determines the B sign word. At slots in D outside M_A union M_B, support identifies the common full bits. All mismatch bits are prescribed. Put into U all agreeing slots outside the mismatch signature; put the other slots into V_A,V_B. Then z=UV_A, w=UV_B. The nonzero residual N(V_A+V_B)/4 depends solely on the decoded D, fixed signs, signature and common full bits in D. (Distinct full masks cannot yield antipodal equal products, and for identical masks the earlier argument applies.) Cancel this residual. The remaining norm N(U) has exponent one at an active slot and two at a common full slot, recovering all remaining common full bits by unique factorization. Thus the full type pair and B point are determined. For fixed signature each F_A corresponds to at most one F_B and conversely, so summing these B quotas does not double-count endpoints.

In particular, for binary row choices partition ALL type words by parity, using the same full angular mask in each color. Toggling the first row gives a bijection from the even types to odd types, with two fixed signed mismatch signatures according to the initial choice in that row. For b>=2 each signature covers exactly half the types on each side, so

    K >= n/2.

For b=1 the single signature gives K>=n. The same argument gives a necessary condition for general type partitions with common anchor: each fixed signed mismatch signature must cover o(n/sqrt(log n)) B points if the target holds. This is a distinct obstacle beyond same-type overlap, not a universal obstruction for arbitrary disjoint type masks. The next possible model should avoid both macroscopic radial overlap and a popular fixed mismatch signature with a common anchor. No conclusion is drawn from merely eliminating these two sufficient obstructions.

## Exact tests and separate replay

radial_overlap.py tests 12 balanced configurations at n=64,256,512. The two overlap modes use all types with half angular quota: common half-space versus complementary parity-dependent angular cosets, respectively. The two disjoint modes partition radial types by parity and use full angular simplex or repeated basis mask. All have identical maximum raw centered endpoint radius within each size. The three common-half-space controls have nonprimitive spectra (their exact common target gcds recorded); the nine remaining configurations are primitive. Every configuration is disjoint and strictly subperiod. Complete mixed palettes are computed with exact squared norms, then separately via N(A)+N(B)-2dot(A,B) from the normalized coordinates. Each actual support is checked by gcd(d,Q) against the explicit support product. For every same-type edge, all target-prime valuations decode its full mask exactly. All same-type labels satisfy the asserted disjointness between masks.

Results: 1,327,104 complete mixed edges and equally many separate replays/support gcd checks; 10,752 same-type edges, 837,632 full valuation tests, 7,792 actual same-type labels summed across the six overlap configurations. At n=512 the type-dependent complementary cosets give 254,080 actual labels (855 support classes), disjoint-simplex gives 252,288 (855 support classes), and disjoint-basis gives 110,528 (1,473 support classes). These are actual finite norm improvements for the repeated-basis disjoint masks relative to the simplex disjoint masks at equal raw radius, not root-scale bounds; every pin in every case remains injective. The nonprimitive common-half-space control is not an equal primitive comparison. Full compact outputs in overlap-summary.json.

matched_replay.py separately reconstructs the actual fixed-signature witnesses for both first-row choices in all six disjoint configurations. Each direction attains exactly n/2 different labels as proved. In these finite cases even the two direction palettes happen to be disjoint, yielding n labels in their union (1,664 exact factorizations summed over all six cases); no general claim of their disjointness.

Same-worker separate review, not external review. Two new arithmetic Lean interfaces staged uncompiled, no changes to foreground checker or shared state. New theorem ordinary proof, not kernel-certified. No official root proof or filing. The preceding simplex support escape remains a genuine asymptotic fingerprint result but not an upper bound for attained norms. The root requires a construction with actual complete palette o(n/sqrt(log n)), or the exact fixed-proportion epsilon/H certificate.
