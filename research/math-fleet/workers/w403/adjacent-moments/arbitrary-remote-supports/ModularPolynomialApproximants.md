# Polynomial moment congruences at arbitrary finite precision

For a finite collection of marks `(v,e)` write its weight as `2^e X^v`, where the velocity `v` is positive. At each velocity the offsets on the same side are distinct. Write `W_d` for the factorial moment with order-`q` coefficient `(d)_q`.

**Theorem.** For every positive integer modulus `N`, there are ordinary and exceptional moving collections such that all coefficients of `W_1(S)−W_3(T)` are divisible by `N`. They can simultaneously satisfy all the following conditions.

* Both sides have exactly `2^A−1` marks for an arbitrarily large even `A`.
* The total velocity on both sides is the same, so the true polynomials have the same degree.
* Each side has least velocity one, at least three quarters of its marks at that velocity, and a mark of velocity at least three. The exceptional side has a pair of consecutive offsets at the same velocity.
* For every sufficiently large integer `t`, substitution `X=2^t` gives two genuine finite sets of positive distinct exponents, with an adjacent pair in the exceptional set and exceptional exponents beyond twice its least exponent.

The actual polynomials differ. Their highest coefficients have odd parts in ratio `2^A+1`, since the counts agree and `((k+2)!/2)/k!=(k+1)(k+2)/2` for `k=2^A−1`. Thus even their numerical values differ at every sufficiently large specialization. The theorem detects a limitation of coefficient congruences with one fixed modulus when both the supports and their cardinalities may vary.

## Ordinary approximation at a power of two

In fact let `P∈Z[X]` have constant one and degree `L≥1`. At precision `2^H` there is an ordinary collection with all velocities at most `(2H−1)L` whose complete moment has polynomial residue `P`. Construct it in increasing degree `j`. For the discrepancy at degree `j`, take its least nonnegative representative modulo `2^H` and place its binary digits at this velocity. Each new mark contributes its singleton coefficient at that degree. Every interaction with another mark has strictly larger degree, so all earlier coefficients are preserved.

A selected bit at grade `j` and offset `e` satisfies `2e≥j/L−1`. This is immediate for `j≤L`. For larger `j`, the coefficient before correction is a sum of contributions using `q≥2` lower-grade marks with total grade `j`. Its integer valuation on such a term is at least
\[
(j/L-q)/2+\nu_2(q!)\ \ge\ (j/L-1)/2.
\]
Here `ν₂(q!)≥⌊q/2⌋`. A sum maintains the bound, as do all the digits of its negative residue. If `j>(2H−1)L`, that lower bound exceeds `H−1`. All remaining coefficients are therefore automatically zero modulo `2^H`, including degrees above the last allocated velocity. This proves the full polynomial assertion. With a fixed ordinary base `C` of positive exponents, the order-`q` factor becomes `q! W_{1+q}(C)`; the multiplier `W_2(C)` of the discrepancy at the singleton step is odd. Consequently the same proof works for each target with constant `W_1(C)` modulo `2^H`.

## The odd part and the support conditions

Write `N=2^h m`, `m` odd, and take `H=max(1,h)`. Start the exceptional side with velocity one and offsets `0,H,H+1`. Its moment is `1+3X` modulo `2^H`. Apply the ordinary construction to that target. The exceptional pair at offsets `H,H+1` will remain in the final sets.

Let `o` be the multiplicative order of two modulo `m` and take `o=1` when `m=1`. Choose an arbitrarily large even multiple `A` of `o`. The odd number `r=(2^A−1)/m` is then integral. On each side fill to exactly `r` provisional marks using fresh offsets at least `H`, taking one filler at velocity three and all others at velocity one. Reserve a velocity-one filler on each side. Raise the speed of the reserved mark on the side with smaller total velocity by the difference of the two totals. This equalizes the total speeds while moving at most two new marks per side away from velocity one. Taking `r≥4(max(initial counts)+3)` ensures the required majority. All added marks are invisible at the stated 2-adic precision.

Now enlarge **each** provisional mark into a block of `m` marks at its original speed. Retain the original offset and use `m−1` previously unused offsets at least `H`, congruent to the original offset modulo `o`. Distinct offsets can be chosen because every residue class has infinitely many representatives. This operation preserves the moments modulo `2^H`, the adjacent pair, and all velocity proportions, while multiplying each count and velocity sum by `m`.

Modulo `m`, all weights in a block are the same monomial. A nonconstant contribution with chosen block counts `q_b` has total `q>0`. Its coefficient is divisible by the product `∏ q_b! binom(m,q_b)`, since `(d)_q/q!` and the multinomial `q!/∏q_b!` are integers. Every nonempty block supplies a factor `m` from its falling factorial. Therefore both complete moments are one modulo `m`; the Chinese remainder theorem gives the asserted coefficient congruence.

## Replay

`node verify-modular-approximants.cjs` constructs the ordinary masks and independently expands the full result by grouped binomial coefficients. The expansion includes every subset size whose factorial coefficient can be nonzero at the tested modulus. For the arbitrary signed target tests it compares every degree up to the actual top. The mixed-modulus tests combine equal-residue monomials with exact integer multiplicities, so even large cardinalities can be checked without instantiating identical residues one by one. The accompanying JSON contains each mixed-modulus row.

The parent adjacent-support problem is due to @kamijyojapan. A different support is allowed for each modulus in this theorem. The signed reduction and its two still unrestricted residuals concern exact equality, which requires conditions beyond this congruence construction.
