# Total binary valuation on an entire fixed-source chain

Let N be an odd positive integer of bit length L. Let q₀ divide N and let an odd sequence descend by qᵢ+1=dᵢqᵢ₊₁, where every qᵢ≥3 and dᵢ≥2. For any consecutive segment t₁,…,tₖ, set vᵢ=v₂(tᵢ+1) and S=sum vᵢ. Define G to be the maximum over 1≤m≤L+3 of m−floor(log₂((-N) mod 2^m)), taking the positive residue. Then

    S + max_i vᵢ ≤ L+1+G,
    (k+1) S ≤ k(L+1+G).

The earlier all-depth argument supplies hⱼ>kⱼ≥0 with N+kⱼ=hⱼtⱼ and hⱼ₊₁=hⱼdⱼ along the segment. Put zⱼ=hⱼ+kⱼ. Then N+zⱼ=hⱼ(tⱼ+1), and zⱼ(tⱼ−1)<2N because the difference is (hⱼ−kⱼ)(tⱼ+1). Since qᵢ₊₁ is odd, dᵢ contains precisely vᵢ powers of two. Thus the sum Pⱼ=v₁+…+vⱼ satisfies 2^Pⱼ | N+zⱼ. Each qᵢ≥3, so zⱼ<N and N+zⱼ<2N; hence Pⱼ≤L and the precomputed columns cover it.

At the terminal tₖ, tₖ−1≥2^(vₖ−1): this follows from tₖ+1≥2^vₖ if vₖ≥2, and from tₖ≥3 if vₖ=1. Inductively tⱼ−1=dⱼ(tⱼ₊₁−1)+(dⱼ−2)≥2^vⱼ(tⱼ₊₁−1). Therefore tⱼ−1≥2^(S−Pⱼ₋₁−1). The inequality for zⱼ gives floor(log₂zⱼ)≤L+1−(S−Pⱼ₋₁). Its congruence modulo 2^Pⱼ gives Pⱼ≤floor(log₂zⱼ)+G. Adding yields S+vⱼ≤L+1+G for every j. Taking the maximum, and then summing the k individual inequalities, proves both bounds.

| Source | L | G | Maximum valuation sum on two consecutive nodes |
|---|---:|---:|---:|
| A | 876 | 10 | 591 |
| B | 978 | 10 | 659 |
| C | 3044 | 13 | 2038 |

For the 25 rank-six terminal rows of length 32 at total support 61, exact low-tip subset valuations for F,P,10321 put the sum of the accounted-for contributions at most 1246, including both fixed A/B secondary primes. If the two unallocated slots are consecutive descendants of C, their combined contribution is at most 2038 and the upper bound is at most 3284, below 3329. If one is furnished by C (bounded by 1523) and the other is any A/B descendant (bounded by 490), the total is at most 3259. In both configurations the fixed high slots have distinct suppliers, so the cofactor words use only the actual low tips. The corresponding two-spare allocations are excluded. This does not exclude configurations with siblings from C or an additional unbounded variable source, and does not change the global rank-six floor of 61 by itself.

The script checks every finite binary column and recomputes the exact row maxima by matching low-order bits in an explicit trie of the square-orbit residues. The result applies to arbitrary descendant depth; it is independent of the fixed degree or dyadic index of the original source.
