# Pointwise brackets inside a prescribed congruence class

Fix Q≥1 such that at most nine of its inert prime divisors with exponent at least two are simultaneous base-3/base-5 Wieferich primes. This includes all Q≤970453984500000^20. For every sufficiently large integer n, there are genuinely represented integers m₋≤n<m₊ with both m₋ and m₊ congruent to n modulo Q and
`m₊−m₋ ≤ 4Q^(3/2)n^(1/4)+Q²`.
In particular a missed input, if one exists, is bracketed within this distance by representations in its own arithmetic progression.

For each of the finitely many residues u modulo Q, the [ten-position theorem](README.md) supplies fixed natural restricted roots, with offset T, and free coordinates x₀,y₀ giving that residue. Replace x₀,y₀ by their least nonnegative residues. For n≡u(mod Q) large enough that s=√(n−T)≥3Q, choose the largest x≡x₀(mod Q) with x≤s−Q. Then s−2Q<x≤s−Q. The positive residual R=n−T−x² satisfies Q²≤R≤4Q√n, by factoring s²−x². Choose the largest y≡y₀(mod Q) with y≤√R (it exists since √R≥Q). The two represented numbers T+x²+y² and T+x²+(y+Q)² have the required residues and bracket n. Their difference is Q(2y+Q)≤4Q^(3/2)n^(1/4)+Q². The starting threshold can be made uniform over u by taking the maximum of T+9Q² over the finite set of chosen offsets.

There is also a version retaining many prescribed offsets. In a compatible progression modulo lcm(8,Q) the [exponent lattice argument](README.md) gives ≫_Q(log n)^j different offsets below n/2 with locally soluble residual, with j as in the [six-class table](../offset-distribution.md). For each such offset choose free coordinates modulo the joint modulus, then use the same rounding. Both one-sided intervals of length O_Q(n^(1/4)) next to n contain genuine representations realizing all these distinct offsets, possibly at different integers. These conclusions provide no assertion that n itself is represented.

The [kernel receipt](../../../../verification/pointwise-representability/quantitative-offsets/bracket.json) also gives the exact integer bound using nested floor square roots, under the sharper threshold n≥T+4Q².
