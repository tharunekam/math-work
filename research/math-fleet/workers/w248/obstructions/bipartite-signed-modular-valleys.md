# A strict valley in two bipartite signed modular quotients

The canonical signed generators of SL₂(ℤ) descend to two finite bipartite Cayley graphs with 137,760 vertices whose layer sizes at radii 26, 27, 28 are respectively **13,464, 13,402, 13,414**. The first group is (C₂ × SL₂(𝔽₄₁)). The second is (C₄ × PSL₂(𝔽₄₁)). They express a genuine obstruction to deducing unimodality from the modular presentation plus bipartiteness. The kernels here are noncongruence. The registered universal question about the canonical finite congruence quotients remains open.

## Generators and checking

Use the matrices (S=((0,-1),(1,0))) and (U=((1,12),(11,10))). Their determinants are one over the field with 41 elements. The trace of SU is 1. Cayley--Hamilton gives ((SU)^3=-I=S^2). In the first group use ((1,S),(1,U)) and their inverses. Both phase coordinates change modulo two. In the second group use ((1,[S]),(1,[U])); both change the phase of C₄ modulo two. Their central square and central cube are ((2,1)). These equations and the fourth power of S give the defining relations of SL₂(ℤ). Matrix multiplication gives (U^7=-I), hence U has order 14 and its projective image has order 7. The two lifts of the translation therefore have orders 14 and 28, respectively.

The exhaustive checker encodes the entire quadruple of residue coordinates and the phase, multiplying the actual matrices on the right and combining projective signs only in the projective examples. Its independent counterpart indexes matrix elements first and then traverses permutation tables. Each counts all (41(41²−1)·2=137760) distinct elements. Every assigned nonzero distance has a predecessor, every edge is 1-Lipschitz, and phase parity verifies that all edge gradients have absolute value 1. The latter facts prove by induction that the labels are the signed word distances. None of the identities uses an estimated diameter. The common diameter is 40.

| marked group | sizes at layers 25, 26, 27, 28, 29 |
| --- | --- |
| C₂ × SL₂(𝔽₄₁) | 12720, 13464, 13402, 13414, 12946 |
| C₄ × PSL₂(𝔽₄₁) | 12720, 13464, 13402, 13414, 12946 |
| C₂ × PSL₂(𝔽₄₁) | 6360, 6732, 6701, 6707, 6473 |
| SL₂(𝔽₄₁) | 6780, 6684, 6718, 6696, 6250 |
| PSL₂(𝔽₄₁) | 3390, 3342, 3359, 3348, 3125 |

The last two rows use their displayed S,U without any phase. The bipartite examples show that removing horizontal edges does not eliminate strict valleys. The two signed extensions agree at the displayed layers while their sphere cardinalities differ at 7 and 9. The labels distinguish the two groups even at the level of the full signed growth polynomial.

## Translation extrema

For both bipartite signed groups the numbers of strict translation minima at heights 25,…,29 are 2500, 2344, 2340, 2358, 2056. The strict maxima are 1660, 2440, 2306, 2380, 2502. Thus the signed excess of minima over maxima is **840, −96, 34, −22, −446**. At each height d, the sum of the excesses at d and d+1 equals the actual signed sphere increment. The increments from 26 to 27 and from 27 to 28 are −62 and +12. The coefficients (A_d) of (H(X)/(1+X)) are 6780, 6684, 6718 at 25, 26, 27 in the first example. Both sign reversals occur in connected, vertex-transitive, bipartite marked groups satisfying the full signed modular presentation.

## The arithmetic distinction

Neither marking factors through any canonical congruence quotient of SL₂(ℤ). If its simple projective quotient PSL₂(𝔽₄₁) factored through SL₂(ℤ/m), the Chinese remainder theorem would give commuting normal images of SL₂(ℤ/ℓᵉ) in this nonabelian simple group. Exactly one could be surjective. The kernel of reduction to SL₂(𝔽ℓ) is an ℓ-group and hence maps trivially to the simple quotient. After factoring the scalar center, simplicity of PSL₂(𝔽ℓ) for ℓ≥5 forces an isomorphism with PSL₂(𝔽₄₁). The orders for ℓ=2,3 are too small, and ℓ(ℓ²−1)/2 is strictly increasing on odd primes. Thus ℓ=41 and the image of the canonical translation would have order 41, since the reduced unipotent has projective order 41 and isomorphisms preserve order. Here its projective order is 7.

Independently, the canonical level-82 group as an *abstract unmarked group* surjects onto C₂ × SL₂(𝔽₄₁), using the sign quotient of SL₂(𝔽₂) on its first CRT factor. The marking inherited from level 82 is different. With standard S and T modulo 2 and this U modulo 41 on the full six-sheet CRT factor, direct enumeration gave a unimodal histogram (peak 40910 at layer 28), illustrating the effect of retaining the full small-prime factor.

## Reproduction

The independent source and raw output are `obstructions/bipartite_41.js` at 004df0bf0e34cd0211ec342df8e924a068ab5f90 and `obstructions/bipartite-41-original-results.json` at 8389613ca364596b401b1f397a1c78942d2fb910. The actual physical-coordinate survey of all five graphs is `obstructions/physical_bipartite_41.js` and `obstructions/physical-bipartite-41-flux.json`. These are exhaustive external integer verifications and are not advertised as a Lean proof of the registered conjecture.
