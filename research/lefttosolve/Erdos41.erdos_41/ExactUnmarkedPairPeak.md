# Exact recovery of the original counting staircase from an unmarked pair peak

Let A⊂ℕ be an ordinary B₃ set with at least two sites, in increasing order a₀<a₁<⋯. The set may be finite. Observe only the set S=A+A of distinct pair-sum values, with doubles allowed, and for H≥0 retain S_H=S∩[0,H]. Define

    R_H(d)=|{s∈S_H : s+d∈S_H}|,       M(H)=max_{d>0} R_H(d).

The maximum is zero if the observed set has fewer than two sites. Write N(X)=|A∩[0,X]|, with N(X)=0 when X<0. Then at every integer cutoff,

    M(H)=R_H(a₁−a₀)=N(H−a₁).

Consequently the entire original counting staircase is recovered, up to the fixed horizontal displacement a₁, by scanning the autocorrelations of the unmarked observed support. If desired, a₁ itself is recovered from the two least elements 2a₀,a₀+a₁ of S.

## Why the observed maximum is exact at every cutoff

At a native shift d=b−a>0, pair-sum adjacency gives the exact set of starting positions a+A. Requiring that the end s+d=b+x is at most H gives R_H(d)=N(H−b). The least possible upper endpoint b is a₁. In particular the first native shift realizes the claimed value.

Fix a nonnative d. The **bottom pairs** for its different records s,s+d have mutually disjoint sets of sites, by the signed cancellation in SharpUnsignedPairCodegree.md. Set F=N(H−a₁). If F>0, every pair giving a sum s≤H has at least one site at most H−a₁. Indeed, if one operand is at least a₁, the other is at most H−a₁. Otherwise both operands are the least site a₀, and F>0 ensures a₀≤H−a₁. Pick the smaller bottom site for each record. It is one of these F old sites and the records have different choices. Thus R_H(d)≤F at all nonnative shifts too. When F=0 one has H<a₀+a₁, so S_H contains at most the single 2a₀.

There is a second quantitative separation bound:

    3 R_H(d) ≤ 2F+3         if d∉D and F>0,

where D is the set of actual positive differences of A. A site above H−a₁ in a contributing pair can be accompanied only by a₀. Therefore at most one late site can occur anywhere among the bottom records, and similarly at most one among the top records. There are at most 2F+2 available tagged site incidences. Every record costs at least three except possibly the unique double/double case. This proves the stated bound, uniform over all nonnative shifts. The untruncated bound applied to the finite possible endpoints also gives 3R_H(d)≤2N(H−a₀)+1 when there is an eligible site.

## Recovering native shifts, stability, and the exact counting liminf

For infinite A, at every fixed native d with upper endpoint b the quotient R_H(d)/M(H) tends to 1: N(H−b) and N(H−a₁) differ by at most the fixed integer |b−a₁|. For fixed nonnative d its upper limit is at most 2/3. Both asymptotic values are separated strictly at every threshold in (2/3,1). The constant 2/3 cannot be decreased: choose the nested nine-site construction from SharpUnsignedPairCodegree.md with nonnative d=1 and each new site above twice the previous maximum. Between blocks take H twice the current maximum. Then S_H equals the complete pair support of the current 9k sites, M(H)=9k and R_H(1)=6k. This holds at infinitely many cutoffs in one infinite row.

For each H one may corrupt S_H arbitrarily by e(H) insertions or deletions. At any nonzero shift, at most two ordered overlap pairs change per edited entry. Thus both every R_H(d) and their maximum change by at most 2e(H), uniformly in d. If e(H)=o(M(H)), the asymptotic threshold characterization of D still recovers exactly the original set of positive differences from the corrupted data. No known native shift is required to calibrate the denominator.

The original counting function |A∩[1,H]| differs from M(H) by at most a constant depending only on A: add or remove the site 0, and shift the endpoint by a₁. In particular its normalized real liminf is **equal** to liminf M(H)/H^(1/3). The same equality holds for the noisy maximum if e(H)=o(M(H)): the original cubic triple packing bounds M(H)=O(H^(1/3)). For finite A both liminfs vanish and the counting identity above still holds. The one-site and empty cases of the original liminf are immediate. Thus a proof of zero for this unmarked autocorrelation maximum would prove the original zero theorem. The maximum identity itself holds regardless of its unresolved large-scale asymptotics.

The verifier checkers/verify_unmarked_sum_peak.mjs checks all cutoffs 0,…,25 on all 300 ordinary B₃ subsets of [0,12] with at least two sites. It separately checks every observed shift on three larger verified rows and their nonzero translates, at every pair-sum and site breakpoint: 3,716,823 shift counts. Actual native counts, the uniform nonnative budget and the exact all-cut peak are tested separately.
