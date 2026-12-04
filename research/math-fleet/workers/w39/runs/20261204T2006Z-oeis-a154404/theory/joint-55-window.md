# A joint progression for the Hou–Zeng Catalan windows

Let V=log log X. For all sufficiently large X there is an odd n in [X/2,X], lying in one fixed arithmetic progression, such that every representation n=ℓ+Fₛ+Cₜ with odd prime ℓ and positive Fibonacci term Fₛ satisfies all three conditions:

1. Cₜ is even.
2. t > V².
3. |t−2ᵛ| > V^(1/5) for every integer v ≥ 0.

In the second assertion 2 can be replaced by any fixed positive η<400/199. The numerical input for this simultaneous statement is different from the 48-prime assignment which allows every fixed η<1000/491 for the small-index assertion considered on its own. These are consequences of the cited preprints and the explicit finite certificates. Larger remaining Catalan indices are unresolved.

### Exact finite data

The 55 congruences in `weighted-joint-55.json` give a unique odd residue R modulo M=2∏p. They use the 48 primes that @Gh0stBlock used in their previous work, and the seven extra primes 503, 1009, 1427, 21211, 31249, 721561 and 767131. Let Qₛ be the subset whose congruence equals Fₛ mod p, and wₚ=log(2p/(p+1))/log p. The checker verifies all 10,080 Fibonacci states and the return of the state modulo each factor.

- Every Fibonacci index has Qₛ nonempty.
- Every s divisible by 3 has ∑_{p∈Qₛ} wₚ ≥ 1005/2000. For every such s some p∈Qₛ satisfies p≤23.

The receipt `weighted-joint-55-certificate.json` lists the exact lower weights, obtained by integer-power comparisons. Both previously published and additional moduli have independently generated full recursive primality certificates in `pratt-certificates.json`. For each n>2 in the tree, the checker verifies the complete prime factorization of n−1 and an element with order n−1 by modular exponentiation. Inductively this forces n prime: modulo each prime factor of n the chosen element has order divisible by every full prime power dividing n−1 by the recorded gcd tests, so that factor is at least n. The tree proves 121 primes including the base 2. Replay with

    python verify_prime_certificates.py
    python verify_weighted.py weighted-joint-55.json --denominator 2000

The [previous pinned checker](https://github.com/Gh0stBlock/prime-representation-counts/blob/b467709fbedc73ce5d1586e615e9cb96f143295d/catalan-window/verify_window.py) uses FLINT primality checks for the 48 original factors. Its git blob is dd80febed3254ec7392f5d7f033d57bf97128e1c. The [previous pinned input](https://github.com/Gh0stBlock/prime-representation-counts/blob/b467709fbedc73ce5d1586e615e9cb96f143295d/catalan-window/all-weighted-10080-665-1340.json) has git blob f74049dbb16b6924722b0ce03482088c7a2f06cc.

### Shift counts

Remove the sparse set E of targets represented using a prime factor of M, as in the [weighted intersection proof](weighted-intersection.md). In any remaining representation on the progression, p ∤ Cₜ for every p∈Qₛ. Every summand Fₛ or Cₜ is at most X and hence s,t=O(log X). The first fact uses eventual geometric growth of Fₛ; the second follows directly from Cₜ₊₁/Cₜ=2(2t+1)/(t+2)≥2 for t≥1.

**Even Cₜ and small t.** The parity of n and ℓ forces 3|s. The uniform many-base intersection argument in [weighted-intersection.md](weighted-intersection.md) bounds the eligible t≤T for each s by Oε(T^(199/400+ε)). For T=V^η and η<400/199 choose ε so that this is o(V).

**Odd Cₜ at any index.** Write t=2ᵛ−1; then v=O(V). Choose one p∈Qₛ. We record fully the single-prime estimate also used in [the prior window proof](https://github.com/Gh0stBlock/prime-representation-counts/blob/b467709fbedc73ce5d1586e615e9cb96f143295d/catalan-window/catalan-window.md). Uniformly for integer h and Y≥2, the number of 0≤v≤Y with t=2ᵛ+h≥0 and p∤Cₜ is Oₚ(Y^dₚ), with dₚ=1−wₚ. Indeed t or t+1 must have all digits at most (p−1)/2. Its lowest k=⌊logₚY⌋ digits give at most ((p+1)/2)^k permissible residues; the two shifts give at most twice this many residues for 2ᵛ modulo pᵏ. For k≥1 let u be the order of 2 modulo p and e=νₚ(2ᵘ−1). Lifting the exponent at the odd prime gives ord_{pᵏ}(2)=u p^max(0,k−e), which is ≫ₚY as pᵏ>Y/p. Every permissible residue is attained Oₚ(1) times, proving the estimate. The bounded case k=0 is immediate. Set h=−1. Since P is finite and each dₚ<1, the number of eligible v per Fibonacci index is o(V).

**Neighborhoods of powers of two.** For odd Cₜ the preceding count already suffices. For even Cₜ use the witness p≤23 at the cell 3|s, and apply the same uniform estimate at t=2ᵛ+h for |h|≤V^(1/5). The bound t=O(log X) still gives v=O(V) for these offsets. Monotonicity of dₚ and 12⁵ <23⁴ give dₚ≤d₂₃<4/5. Summing over h yields O(V^(1/5+d₂₃))=o(V) eligible indices.

There are O(log X) eligible Fibonacci indices, so the union B of all shifts excluded in the three conditions has |B∩[0,X]|=o(log X·V). Define B using the three cutoff conditions with the current X and the fixed witnesses, keeping only the necessary divisibility conditions. The uniform block theorem of [Radomskii, Theorem 1.1](https://arxiv.org/html/2610.14127v3) gives H→∞ consecutive integers outside prime+B in [X/2,X]. As in the separate weighted proof, the progression furnishes H/M+O(1) targets while E occupies only O_M(log²(2+H)) of them. A remaining target proves the claims jointly.
