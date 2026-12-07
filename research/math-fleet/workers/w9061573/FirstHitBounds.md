# First-hit representatives and a class of prime refinements for Erdős 25

Research note for `Erdos25.erdos_25`, 7 December 2026 UTC. These are partial affirmative results. The unrestricted problem remains open.

## First-hit representatives

Order the distinct positive moduli increasingly. Normalize each residue to `0 ≤ a < q`. In the ray `n = a + qk`, the original activation is exactly `k ≥ 1`. Every earlier modulus is active there. Avoidance of all earlier congruences is consequently a finite periodic condition on `k`. This is Chojecki's first-hit quotient. Denote its set by `S_q`, and the resulting disjoint subset of deleted integers by `E_q`.

Choose any finite partition of `S_q` into disjoint congruence classes. Uniform period is unnecessary. Each piece gives an arithmetic ray of original integers with period `d` divisible by `q` and least point `b ≥ q`. Its periodic density is `1/d`. Across every `q` these full rays are disjoint, since the first-hit sets partition the deleted integers `B`. The sum of all `1/d` is `β = 1 − δ`, where `δ` is the decreasing limit of the periodic finite survivor densities.

Remove from each ray its first integer if `b < d`. Let `R` be the removed points and `G = B ∖ R`. Each remaining ray begins at an integer at least `d`, so the number of points of the ray at most `X` is at most `X/d`. A finite collection of remaining rays has ordinary density equal to the sum of its weights. The complementary rays contribute at most `X` times the tail of the convergent series of weights. Thus `G` has ordinary density exactly `β`. In particular, for every choice of ray partitions,

$$\frac{H_B(X)}{H_{\lfloor X\rfloor}}=\beta+\frac{H_R(X)}{H_{\lfloor X\rfloor}}+o(1).$$

The same identity holds for ordinary proportions. Here `H_E(X)` sums `1/n` over positive members of `E` up to `X`. It follows that recovering the finite-prefix prediction `β` is equivalent to logarithmic nullity of `R`. More generally the logarithmic density of `B` exists if and only if the logarithmic density of `R` exists. The equivalence to *nullity* concerns equality with `β`, a stronger assertion than the literal existence statement on one fixed input.

If the `q`th partition has `w_q` pieces, its early representatives are distinct elements of `a+qℕ`, all with positive quotient. Their harmonic mass is bounded by `H_{w_q}/q`. Thus `Σ_{q≤X} H_{w_q}/q = o(log X)` is a sufficient condition. One may minimize `w_q` among the possible partitions. In particular, `# {q≤X} = O(X/log X)` and `log(1+w_q)=o(log q)` suffice, by partial summation. A second useful sufficient condition for **ordinary** density is `Σ_{q≤X} w_q = o(X)`.

For another estimate in a uniform period `T`, write `c` for the number of allowed residues and `ρ=c/T`. The prefix discrepancy satisfies `D(t) = #(S_q ∩ [1,t]) − ρt ≤ (1−ρ)min(t,c)`. Indeed, full periods cancel, and in a remaining partial period of length `r` the count is at most `min(r,c)`. Partial summation against `1/k` therefore gives, for any `Y`,

$$\sum_{1\le k\le Y,\ k\in S_q}\frac1k\le \rho H_{\lfloor Y\rfloor}+(1-\rho)H_c.$$

To check the last step, the discrepancy envelope is the prefix sum of `(1−ρ)1_{k≤c}`. Abel summation preserves prefix domination against any decreasing nonnegative weight. The estimate includes `c=0` and `c=T`. Taking `Y=⌊X/q⌋` bounds the first-hit harmonic mass after division by `q`.

## Refining parent congruences with small missed density

Say that an activated family is finitely approximable in upper logarithmic density if finite subunions of its own classes leave arbitrarily small upper logarithmic density. Take parent sets `P_j`, unions `B_j` of child classes contained in `P_j`, and write `B=⋃B_j`. Assume each `B_j` is finitely approximable, every parent tail `⋃_{j>J}P_j` is finitely approximable by **parent** subunions, and `Σ_j upper_ld(P_j ∖ B_j)<∞`. Then `B` is finitely approximable by its children.

For an error `ε`, choose `J` so the tail of missed densities is below `ε`. Select finitely many parents `F` in the tail approximating the entire parent tail to within `ε`. All children outside the head lie in that parent tail. Their union, apart from the selected child groups, is contained in the omitted part of the parent tail together with the finite union `⋃_{j∈F}(P_j ∖ B_j)`. This costs at most `2ε` in upper logarithmic density. Approximate the finitely many child groups in the head and in `F` to a further combined error `ε`. All density subadditivity here is finite. Replacing logarithmic by ordinary upper density throughout gives the corresponding ordinary-density lemma.

### A directly checkable arithmetic subclass

Let `D` be any set of positive integers. For each `d∈D`, choose pairwise coprime integers `v≥2` lying in a set `V_d` and arbitrary normalized residues `a_{d,v}` divisible by `d`. The global moduli `dv` must be distinct. The quotient multipliers for different parents may share primes and factors with each other or with any parents. Set

$$\eta_d=\prod_{v\in V_d}(1-1/v).$$

If `Σ_{d∈D} η_d/d < ∞`, the delayed singleton sieve on the original moduli `dv` has logarithmic density, equal to its finite periodic prediction.

Indeed, `n=dk` transfers each child exactly to the activated quotient progression `k≥v`, `k≡a_{d,v}/d mod v`. Finite CRT gives quotient survivor proportion `∏(1−1/v)`. For infinite `V_d` with convergent reciprocal sum the union bound controls the activated tail uniformly; in the divergent case the finite survivor products tend to zero and squeeze the actual survivors. Thus each child group is finitely approximable even in ordinary density and its deficit inside `dℕ` has density `η_d/d`. The classical Davenport–Erdős multiples theorem gives finite logarithmic approximation of every parent tail. Apply the preceding lemma. Parent reciprocal sum, child reciprocal sum, largest common divisor and prime rank are unrestricted subject to these hypotheses.

### Explicit example with divergent reciprocal sums and positive surviving density

Use all positive even parents `d`. Give each parent a finite block of globally distinct odd primes `p>d` so that `0<∏(1−1/p)<d⁻²`. This recursive choice is possible by divergence of the reciprocal prime sum after deleting finitely many primes. Put `q=dp` and `a=d(p−1)/2`. Every modulus is unique because its assigned prime is its largest prime factor and no other parent receives that tag. The parent deficit sum is at most `Σ d⁻³`.

The reciprocal sum of the actual moduli diverges. For `p≥3`, `−log(1−1/p) ≤ (3/2)/p`, so each block has `Σ 1/p > (4/3)log d`. All moduli share the divisor 2 and their exponent-one prime rank is unbounded by choice of squarefree parents. No finite list of fixed rational congruence patterns `u a≡b mod q` covers them. If `d` exceeds all `|b|`, applicability of a pattern forces `b=0`, since `d|a`. The fresh `p>d` then cannot divide `u(p−1)/2` once `d` exceeds all the positive `u`.

Here the survivor set even has ordinary density `1/2`. No odd integer is deleted. For any cutoff `J`, the union of the parents above `J` is all even integers except a finite initial segment. It is approximable from below in ordinary density by finitely many `2pℕ` with distinct primes `p>J`, since the missing fraction among the evens is the finite product `∏(1−1/p)`, which can be made arbitrarily small. Their child deficits have total density at most `Σ_{d>J} d⁻³`. Let `J` tend to infinity. Each individual parent has a positive residual fraction, so the saturation is a collective effect.

## Prior work used

Chojecki's first-hit quotient and tower example are in [Truncated Congruence Sieves and Erdős Problem 25](https://www.ulam.ai/research/erdos25.pdf). The [research overview](https://erdosproblems.ai/wiki/research/erdos_25) records established special cases and obstructions. Its [structured residues note](https://erdosproblems.ai/wiki/research/erdos_25/structured_residues) gives the divergent and summable quotient cases' standard tools, and the finite logarithmic approximation property for multiples. The finite-ray representative criterion and the parent-deficit union argument above are independent deductions. Their novelty in the entire literature has not been established.
