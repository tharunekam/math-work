# C39: optimal grid-supported quotient approximation exponent

**Scope.** For each of the 22 primitive length-seven ratios listed in C38, the maximum exponent (7e/s) of a nonconstant rational map on the simultaneous-sign quotient, regular at infinity and having pole divisor of degree (s) supported on the rational grid, with contact order (e) at infinity, is exactly (14/5). This is a global obstruction to this auxiliary-map strategy, NOT an integer-point classification or a solution of JSP-000550. No classification of equality cases with repeated poles is claimed.

## Residue equations

Put (F(X)=X^7-14X^5+49X^3-36X), (S:F(y)=rF(x)), and (C=S/(x,y)\mapsto(-x,-y)), with grid representatives as in QUOTIENT_POLES.md. The 7 infinity points are conjugate because (A^7-r) is irreducible for each listed ratio (a prime valuation not divisible by seven). Rationality gives identical contact orders at these points. Assume the map (f) is finite at infinity, with contact at least (e).

Consider invariant differentials on S of the form (x^i y^j dx/F'(y)), with (i,j\ge0), (j\le6), (i+j) odd and (i+j\le2e+3). They are regular on the affine smooth curve: if (F'(y)=0), use (dy/(rF'(x))). With (t=y/x,w=1/x^2) at infinity the relation is
[
t^7-r-14(t^5-r)w+49(t^3-r)w^2-36(t-r)w^3=0.
]
The upstairs differential order is at least (4-i-j); downstairs its pole order is at most (e), since the quotient ramifies with degree two there. Up to a common minus sign, its upstairs residue is the coefficient of (w^{(i+j-5)/2}) in
[
t^j/(7t^6-70t^4w+147t^2w^2-36w^3)
]
(or zero if (i+j<5)). Expand in the field Q[A]/(A^7-r), with t(0)=A. The derivative 7A^6 is a unit at the selected primes. The residue belongs to the trace-zero subspace by the global residue theorem. Thus the rational residue map has rank at most six. The modular matrices have rank exactly six; a unit minor supplies a p-integral basis of the rational kernel reducing to the full modular kernel. For e=3 the 26 monomials yield dimension 20; for e=4 the 33 monomials yield dimension 27.

For each differential in this kernel, f times that differential has residue zero at all infinity points (the constant term of f contributes zero residue and its remaining terms vanish to order at least e downstairs). The only remaining possible residues are over the grid. At a nonorigin grid representative (i,j) use u=x-i, with F'(j) nonzero and a p-unit. The coefficient for the pole u^(-k) is twice the coefficient of u^(k-1) in the differential divided by du, because the two lifts have equal residues. At the origin the quotient parameter is x^2; the column for the pole x^(-2k) is the coefficient of x^(2k-1), with no factor of two. Consequently the residue theorem gives a homogeneous linear system in the principal-part coefficients of f. These coefficients are rational. If its columns are independent mod p, they are independent over Q, so all principal parts vanish; then f is regular on the entire projective curve and constant.

## Exact certificate and scope

C38 reduced strict improvement to the six (e,s) pairs (3,5),(3,6),(3,7),(4,7),(4,8),(4,9).

For e=3, the new Python generator computes the columns exactly mod 1009 and 1013, asserting rank six for the residue map, formal curve relation, inverse identities and trace condition. Every effective grid divisor of degree d is a multiset of d indices from 25 possibilities. Repeating an index chooses the next pole-order column; hence the first C++ algorithm enumerates all prefix column sets up to d=7, checks their independence by incremental elimination and records any dependency. At each prime and each ratio the counts for d=1..7 are 25,325,2925,20475,118755,593775,2629575 = binom(24+d,d). No failures. A second C++ algorithm bijects ordinary 7-subsets of 31 positions with the maximal multisets, uses row elimination from scratch on a deterministic projection to nine rows (falling back to full matrices if necessary), and verifies every maximal multiset at 1013. No fallback or failure. All smaller sets extend to a maximal one. The two algorithms share the generator, not the elimination or enumeration method. This establishes e=3 impossible for s<=7.

For e=4, the predecessor's sparse certificate at 1009 and 1013 has 2,545,950 tests per prime with no failure. The rank-25 simple columns are sent to an identity block in dimension 27. For excess a<=7 (C38 ramification bound), with forced repeated support S, at most b=9-a-|S| additional simple slots can occur. Any extra-column dependence must have coefficients in the kernel J of the bottom two rows. The code either finds J=0 or certifies that any nonzero vector in J hits at least b+1 available rows by finding b+1 disjoint full-rank row bases (with exact fallback where needed). This contradicts the remaining slots. The number of repeated patterns by excess a=1..7 per ratio is sum over 1<=s<=min(a,9-a) of binom(25,s)binom(a-1,s-1), giving 25,325,2925,20475,65625,24525,1825. Reviewed predecessor source and receipts at 310b2c36bc3be0cf20d1ddc05bf3878cddd995e9; these are not new reruns. Together all six strict-improvement pairs are excluded. C33 shifted-square realizes 14/5. No stronger original height cutoff follows.

## Reproduce

Decode seven-term/c39-replay.tar.gz.b64 and verify archive SHA256 fe8116ac65624604464cb19ee5346dcb0a68b59fcbf456c8736b35add6a8e3d4. Extract and run sh replay.sh. All constituent hashes, exact raw outputs and progress logs are included; matrices regenerated with hashes. Original generator and individual C++ computations executed; convenience driver assembled afterward and not separately run. New tests: 74,048,810 per prime and independent terminal 57,850,650 at 1013, total 205,948,270. No new Lean check or separate agent review. Predecessor e4 receipt blobs e62fe3f80914281265de61ef2a8b7324ffb199c6, 23da8c8c61f24f2926d39a3cbc64027d8f4702ba, 4add83693c9738034befbba95ba53ffe57c1faec.

## Next

Do not rerun grid-pole improvement searches: their optimal exponent is settled. A review of Calegari–Dimitrov–Tang, arXiv:2510.04156 section 3.2 Proposition 3.3, found an asymptotic effective radical approximation measure but no verified explicit exponent below 14/5 for these small degree-seven radicals. Do not use it as a terminal cutoff without explicit constants and parameter verification. Pursue specialized global Mordell–Weil bounds/index, genuinely different non-grid arithmetic functions, or all-length arguments/counterexample. All 22 primitive length-seven integer equations and arbitrary-length JSP-000550 remain unresolved. No prize submission.
