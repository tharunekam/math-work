# Independent audit of all layers in dimensions 7 through 16

**Conclusion.** The finite calculation establishes coefficientwise nonnegativity of the original cumulative polynomial at each n=7,…,16. I found no discrepancy in the normalized exponents, integer capacities, edge criterion, or treatment of layers left over from the anchor calculation. The result is a finite mathematical/computational certificate. It has no accompanying Lean proof or official root-checker receipt.

## Coverage and provenance

The receipt contains every z degree d=0,…,2n(n−1) exactly once in every dimension. There are 2,590 layers: 2,304 common-anchor flows, 266 translated-orbit flows, and 20 layers with nonnegative ordinary orbit coefficients. The last two at every n have upper degree 0 and 1. For each flow the recorded integer delivery equals the integer demand. I independently recomputed the full RHS scalar demand on all 2,304 accepted anchor layers.

| n | All layers | Anchor | Translated orbit flow | Ordinary coefficients |
| --- | ---: | ---: | ---: | ---: |
| 7 | 85 | 67 | 16 | 2 |
| 8 | 113 | 96 | 15 | 2 |
| 9 | 145 | 122 | 21 | 2 |
| 10 | 181 | 154 | 25 | 2 |
| 11 | 221 | 186 | 33 | 2 |
| 12 | 265 | 235 | 28 | 2 |
| 13 | 313 | 278 | 33 | 2 |
| 14 | 365 | 332 | 31 | 2 |
| 15 | 421 | 387 | 32 | 2 |
| 16 | 481 | 447 | 32 | 2 |

The SHA-256 of `contraction/finite-exact-receipt.jsonl` is 7f5bea9fab2156c83f387355aafa57e992e7604fdcedff7a1649faa80fc407db. All five source hashes in its header match the files, including the partition generator and integer Dinic implementation. The certificate generator checks each actual flow edge's residual/reverse pair, capacity interval, source delivery, sink receipt, and conservation at every internal node. The stored receipt includes the digest and totals for each flow. The edge vectors can be regenerated from the sources. The digests alone do not expose their individual edge amounts for an independent balance check. I audited the generating and validating code, cross-checked the receipt, and performed independent representative calculations without rerunning all ten instances.

## Anchor graph

Use m=n−1, r=2m, D=nr and s=D−d. The scale is exactly 2ⁿ nʳ. A RHS class indexed by h,t has integer prior weight nʳ binom(m,h), minimum exponent a=2h+tr, and upper exponents (2n+2h−2t) repeated m−h times and (2h−2t) repeated h times. For fixed distinguished count k₀ and sorted, zero-padded upper occupancies p, the LHS orbit has minimum exponent b=nk₀ and upper exponents λ=np. Its integer prior weight is

    2ⁿ r! m! / [ k₀! ∏ᵢ pᵢ! ∏ᵥ multiplicity(v)! ].

This counts labeled draw sequences and distinct assignments of p to upper boxes. Every sequential integer division in the implementation is exact because the product of its divisors divides the numerator. The partition generator enumerates every sorted p once. The code also checks that the sum of priors is the full scale 2ⁿ nʳ.

At the common anchor j=max(a,b), both upper vectors have remaining degree U=D−j. The most balanced vector obtained by deleting from λ caps each entry at the largest integer k for which Σmin(λᵢ,k)≤U. Distribute the remaining U−Σmin(λᵢ,k) single units to eligible largest entries. There are enough: raising k by one would exceed U, except at k=max λ where the remainder is zero. The result is sorted and attainable. For each integer t its call sum Σ(vᵢ−t)₊ equals max(0,U−Σmin(λᵢ,t)). Every allowed deletion has a call sum at least this large. Hence this vector is minimal in majorization. The most extreme deletion from the RHS has top-k sums min(U,original top-k sum), attained by deleting the smallest entries first. Thus the generator's prefix test guarantees **every** donor deletion majorizes **every** target deletion. This integer balancing uses no rounding of weights or relaxations.

An active donor where b≤d has layer mass equal to its prior times binom(D−b,s), and the target has the corresponding factor binom(D−a,s). Restricting to these layers gives d≥j on every used edge. The common-anchor identity proved in the asymptotic audit gives ordered coefficientwise dominance of the two normalized layer polynomials. Grouping donors by their allowed target mask preserves this property for any split of a group among its allowed targets. Full flow from demands to groups guarantees that all demands are met and that no donor-group capacity is spent twice. Fractions used to report the deficit of a failed anchor layer affect only its diagnostic display.

## Residual graph

For a positive-part shape p of length q≤m, `residual_flow.calc` gives the coefficient of one fixed labeled monomial of the scaled translated polynomial. On the LHS the recursion allocates k of the remaining labeled draws to each of the q active coordinates and contributes binom(nk,pᵢ). The final factor (n−q)^(r−Σk) accounts for all completions among the other labels. On the RHS, for a pure-term subset of size l<n the exponents are low ℓ=2(n−1−l) off that subset, and ℓ+2n on it. The sum over such subsets is the coefficient of vˡ in

    (1+v)^(n−q) ∏ᵢ [binom(ℓ,pᵢ) + v binom(ℓ+2n,pᵢ)].

The l=0 and l=n subsets yield the identical exponent vector (r,…,r), explaining the doubling for l=0 and omission of l=n. The returned subtraction 2ⁿ L−nʳ R uses the same positive integer scale as the anchor calculation. Multiplying by the number of distinct permutations of p, including the unrepresented zero entries, gives its coefficient as a normalized orbit mean.

Every internal edge in the residual graph moves one unit from a to b with a≥b+2 and re-sorts. All length constraints are respected, including transfers into a zero coordinate. Such a balancing edge gives an ordered coefficientwise Muirhead difference with nonnegative coefficients after the cumulative substitution. With supply from positive weights and demand at negative weights, the flow decomposition telescopes along the edges. Flow conservation leaves only a nonnegative surplus of positive normalized orbit means when all debts are saturated. If there are no debts each orbit already has nonnegative coefficient. This proves every layer assigned to either residual method.

## Independent computations

The script `independent_check.py` imports no code from the certificate author. For n=7 it enumerated every labeled occupancy vector, combined its exact multinomial weights, and rebuilt the allowable edges using minima of donor call sums and maxima of target top-prefix sums. Enumerating all 16,383 nonempty subsets of target classes verified the weighted Hall inequalities at d=12 and 66. At d=67 it independently found a negative Hall slack, reproducing the handoff to a residual proof. For n=7 at s=0,…,5 and n=16 at s=0,…,3 it directly multiplied the original power and product polynomials at z=1 with exact monomial truncation. These integer coefficients, summed with orbit multiplicities, reproduce the recorded residual demands. A separate weighted Hall test on full majorization verified the sampled residual layers. Homogeneity determines the unique z-power in every such direct coefficient. Re-running the script also checks the source hashes, coverage and all accepted anchor demands.
