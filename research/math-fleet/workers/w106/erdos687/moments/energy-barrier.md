# A limitation of the separate second-moment bounds

Fix 0 < ε < 1/2 and ε < α < 1. Let H = ⌊x^(1+ε)⌋, z = ⌊x^α⌋, Q the product of primes through z, and V = φ(Q)/Q. After choosing one forbidden residue for each prime through z, let S be the remaining sites in [1,H], N its size and cᵣ the counts of S in residue r modulo a remaining prime p.

For each p let Bₚ be the largest integer 0 ≤ m ≤ N that passes the **minimum-energy upper-bound test**: its observed energy Eₚ = ∑ cᵣ² is at least the minimum possible sum of squared counts in an integer histogram of total N with one specified entry m. This test does not check other information such as which integer energies above the minimum are realizable. Bₚ is the *uncapped* integer bound reported in the finite benchmark. It may exceed the geometric upper bound ⌈H/p⌉ on the size of any single row. For all sufficiently large x, there is a small-prime profile for which
`∑_{x/2<p≤x} Bₚ > N`.
Consequently, the deterministic bound based on summing these individual integer collision capacities cannot prove the conjectured estimate uniformly for these cutoffs. This is a limitation of this specific certificate, not a construction of a covering system.

## Average centered energy

Choose a translate b uniformly modulo Q and define S = {i ∈ [1,H] : gcd(b+i,Q)=1}. By CRT this ranges over all small-prime profiles. Write X_l for the survivor count on an interval of length l under a uniform translate. Its mean is lV. In each fixed row modulo p, the sites form an arithmetic progression with length Lᵣ ∈ {⌊H/p⌋,⌈H/p⌉}. Since p is invertible modulo Q, multiplication by its inverse shows cᵣ has exactly the same law as X_{Lᵣ}. The counts for different r need not be independent. Linearity gives
`E[Eₚ−N²/p] = ∑ᵣ Var(X_{Lᵣ}) − Var(X_H)/p + V²(∑ᵣ Lᵣ²−H²/p)`.
The final term is nonnegative.

The preceding W66 squarefree variance formula is
`Var(X_l) = ∑_{d|Q} t_d (l mod d)(1−(l mod d)/d)`,
where `t_d = ∏_{q|d}(1/q) ∏_{q|Q/d}(1−2/q)` and ∑t_d=V. Thus Var(X_H) ≤ HV. Under the probability weights t_d/V, the primes independently divide d with probabilities 1/(q−1), including probability one at q=2. Uniformly for x/2 < p ≤ x we have Lᵣ ≤ 3 x^ε for large x. The probability that d has a prime factor in (6x^ε,z] stays bounded below by a positive constant: Mertens' reciprocal-prime theorem gives ∑_{6x^ε<q≤z} 1/(q−1) → log(α/ε)>0, and the complement probability is at most the exponential of the negative sum. On this event d>2Lᵣ and its variance summand is at least Lᵣ/2. Hence Var(X_{Lᵣ}) ≫ Lᵣ V, with constants depending on ε,α, and uniformly in these p we obtain
`E[Dₚ] ≫ HV`, where `Dₚ = Eₚ − N²/p`.

## From energy to an inflated capacity

For any 0 ≤ m ≤ N put q=⌊(N−m)/(p−1)⌋ and r=(N−m) mod (p−1). With an entry m, the minimum energy is attained by filling the other entries with q or q+1. It is
`N²/p + p/(p−1)(m−N/p)² + r(1−r/(p−1))`.
The last term is at most p/4. If Dₚ ≥ p/4, take m as the integer part of N/p + √((p−1)/p·(Dₚ−p/4)). This quantity does not exceed N since Eₚ ≤ N². If rounding takes m below N/p, the actual histogram already has an entry at least m, so Bₚ ≥ m. Otherwise the minimum energy at m is at most Eₚ. This proves, also when Dₚ < p/4,
`Bₚ ≥ √((p−1)/p) √((Dₚ−p/4)₊) − 1`.

Every cᵣ ≤ ⌈H/p⌉, so 0 ≤ Dₚ ≤ Eₚ ≤ 2H²/p for sufficiently large x. On the whole range of possible Dₚ the square-root term is at least (Dₚ−p/4)√p/(√2 H), including when the latter is negative. Since HV/p tends to infinity, taking expectations yields E[Bₚ] ≫ V√p for x/2 < p ≤ x. Here V ≍ 1/log x, so the subtractive constant 1 can be absorbed. The prime number theorem now gives
`E[∑_{x/2<p≤x}Bₚ] ≫ V x^(3/2)/log x`,
whereas E[N]=HV. Their ratio tends to infinity for each fixed ε<1/2. Some actual profile therefore has strict inequality as claimed.

This is a paper argument. The companion Lean file verifies the histogram inequalities and the covering criterion. It does not formalize the probabilistic limit or the cited prime-distribution estimates. No restriction on simultaneous row intersections or higher histogram moments is used in this barrier.

The argument does not cover a certificate that sums min(Bₚ,⌈H/p⌉). In particular its expected lower bound for Bₚ on the upper half of the prime range can exceed the room in any single residue class. Incorporating this readily available cap changes the method; the finite benchmark separately records this case.

In the earlier shallow range α<1/e, the existing W66 first-moment obstruction still applies even with genuine upper caps: any valid bound for the maximum row is at least the average N/p, and ∑_{z<p≤x}1/p→log(1/α)>1. The new uncapped calculation extends past this shallow range without giving a capped obstruction there.
