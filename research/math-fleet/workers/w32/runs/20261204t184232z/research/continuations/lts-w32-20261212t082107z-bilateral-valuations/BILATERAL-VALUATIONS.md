# Bilateral prime-power valuation decoding (research only)

New continuation lts-w32-20261212t082107z-bilateral-valuations. Parent readback: 5ce0fd0ffd952e87297e4f637876b7056f8681de. Operations generation 145 was active through 08:26:15 UTC, so this is a separate construction subtask; no shared state or aggregate changes.

## Exact theorem, arbitrary masks and both colors contaminated

Let distinct odd split primes p_i=π_i conjugate(π_i), e_i≥1, and z(w)=product_i π_i^{e_i} or conjugate(π_i)^{e_i}, selected by word w. A and B are arbitrary finite disjoint masks of points s z(w) and -t z(v) with positive integer scalars; allow multiple radial levels for each angular word. Fix a pin A=s z(w); write a_i=v_{p_i}(s), b_i=v_{p_i}(t), l_i=v_{p_i}(|A-B|²). All norms are actual squared Euclidean distances. Interchanging colors gives the identical argument.

For equal orientations, the two Gaussian-prime valuations of endpoints are (a+e,a),(b+e,b) (or swapped). The valuation of each coordinate difference is at least the smaller endpoint valuation, with equality when distinct. Hence l≥e+2 min(a,b), with equality if a≠b. For opposite orientations, valuations are (a+e,a),(b,b+e). If |a-b|<e then both minima are strict and l=a+b; if |a-b|>e, both minima are strict and l=e+2min(a,b); at equality l≥e+2min(a,b). This uses UFD in Z[i], and v_p(N(z))=v_π(z)+v_conjπ(z); endpoint factors at other primes and signs are units at these primes. The boundary may have cancellation, so equality is not asserted there.

In particular l<e decodes an opposite orientation and b=l-a. Conversely a+b<e implies that every opposite orientation is detected. Thus with a_i+b_i<e_i for all target points and rows, the actual distance label at a fixed pin determines the target word, even if every pin and every target scalar is divisible by selected active primes. A circle meets a fixed line in at most two points, so K≥ceil(|B|/2), including arbitrary radial quotas and correlated masks. This does not need generic radial residues or same-layer presence. For the recent distinct-ratio product radial cube with active coprime primitive factors and scalars coprime to all active norms, the same reduction (choose one prime from each of U_i and V_i) makes the pinned map injective because each angular word belongs to exactly one layer. This improves the diagonal-only bound for that family and is independent of the generic residue choice.

## Weighted unresolved-mismatch budget

For a fixed actual label L, let D={i:l_i<e_i}. True mismatch set is D union E, E disjoint from D. Each i in E consumes b_i≥max(e_i-a_i,0), while i in D consumes b_i=l_i-a_i≥0. Therefore, if all target scalars t≤T, every possible E satisfies

    (product_{i in D} p_i^(l_i-a_i)) (product_{i in E} p_i^max(e_i-a_i,0)) ≤ T.

In fact this product divides t. Let C_A(L) be the number of subsets E of the complement satisfying the inequality. Since every possible E determines a single angular word, the actual pinned fiber has at most 2 C_A(L) targets. For the special one-scalar-per-word masks the factor two can be dropped. Uniformly, if M_A counts all subsets whose product of p_i^max(e_i-a_i,0) is ≤T, then K≥|B|/(2 M_A). These are necessary-condition counts, NOT actual distances. Root-scale compression requires M_A/sqrt(log n)→∞ at every pin (in either color) along a successful sequence. This is an explicit weighted cost obstruction with bilateral nonunit scalars, unlike unit-pin erasure bounds; not an unrestricted root theorem.

## Experiments

Exact BigInt Cartesian enumeration over two-sided nonunit scalar assignments, constant-weight and full masks, exponents 1,2,3, five widely separated split-prime prefixes. The controls rotate radial assignments without changing each color's scalar multiset, angular base norm or maximal squared radius. Each row uses every mixed pair; pinned valuation/candidate assertions checked at both colors. e=3 always decodes; e≤2 permits unresolved mismatches. All candidate counts are separate from actual palettes. No claim of growing prime mass or subperiod radius, global optimality, or official checker acceptance. Selected moduli and controls are worker choices. Independent replay still pending. Local Lean absent; staged elementary interfaces uncompiled.
