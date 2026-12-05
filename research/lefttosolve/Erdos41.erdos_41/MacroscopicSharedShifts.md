# Macroscopic shifts and colored triple-sum collisions

Let Q₁,Q₂,Q₃ be pairwise disjoint finite subsets of an integer B₃ set A. Write nᵢ=|Qᵢ| and let Dᵢ be the diameter of Qᵢ, with diameter zero for an empty color. Put m=max nᵢ and D=max Dᵢ. For a nonzero integer t outside A−A, let B(t) count the translates z,z+t of colored triple sums which share at least one vertex. The vertices come from the same color on both sides. The following estimates retain the size of the actual integer shift.

For each color pair ij, let rᵢⱼ count representations of t as the difference between two ij-colored pair sums. Let kᵢ=Σⱼ≠ᵢ rᵢⱼ and r=r₁₂+r₁₃+r₂₃. Then

    B(t) = n₃r₁₂ + n₂r₁₃ + n₁r₂₃,
    Σᵢ<ⱼ (|t|+Dᵢ+Dⱼ) rᵢⱼ ≤ Σᵢ nᵢ Dᵢ,
    B(t) ≤ m floor(D(n₁+n₂+n₃)/(2D+|t|)) ≤ 3m² D/(2D+|t|).

In particular the diameters concern each color individually. Translating the centers far apart does not affect the parameter D. When the signed shift is a nonzero single difference of A, the separate bound B(t)≤m² in SharpSharedVertexBound.md applies.

## Proof by comparing the unused vertices

Reverse the sign of t if necessary. In a record giving t>0, write the pair of greater sum on the positive side. No vertex of a record can occur on its own opposite side, since cancellation would express t as a single difference. Across all three color pairs, positive endpoint sets of distinct records are mutually disjoint. Indeed, if two records share a positive endpoint, subtracting their equations yields an equality of three-term sums. By B₃ the multisets agree. The remaining positive endpoint of the first record must match the remaining positive endpoint of the second, since it cannot match a negative endpoint of its own record. Cancelling then identifies the negative pairs as well. The same proof applies to the negative endpoints. Consequently each color has exactly kᵢ distinct positive vertices and kᵢ distinct negative vertices.

Summing the positive-minus-negative endpoint differences of all records gives rt. In each color this equals the sum of unused negative-side vertices minus the sum of unused positive-side vertices. There are nᵢ−kᵢ vertices on each unused side. Their difference of sums is at most (nᵢ−kᵢ)Dᵢ. Thus rt≤Σᵢ(nᵢ−kᵢ)Dᵢ. Substituting kᵢ gives the weighted inequality above. Replacing each Dᵢ by D in the unused-endpoint bound gives r(2D+t)≤DΣnᵢ.

A record of type ij lifts to a shared colored-triple pair by choosing any vertex in the third color. The pair has exactly one common vertex since t is outside A−A. Unique colored representations recover this vertex and the record, proving the formula for B(t).

There is also a version using the individual order statistics. Sort Qᵢ as x₁≤⋯≤xₙ with n=nᵢ, put h=min(kᵢ,n−kᵢ), and define Uᵢ(kᵢ)=Σⱼ₌₁ʰ(xₙ₊₁₋ⱼ−xⱼ). Among size-kᵢ subsets the maximum possible sum difference equals Uᵢ(kᵢ), by taking the largest and smallest kᵢ entries and cancelling their intersection. Therefore r|t|≤Σᵢ Uᵢ(kᵢ).

## A sharp family for fixed ratios of shift to diameter

For every fixed integer L≥2 there are ordinary integer B₃ examples with m→∞,

    |t|/D → 2/(L−1),    B(t)/m² = 3(L−1)/(2L).

This equals the upper envelope 3/(2+|t|/D) in the limit. Thus the estimate is sharp at an infinite family of macroscopic ratios, including 2, 1, and 2/3.

Fix M≥1. For each of the color pairs 12,13,23 introduce M independent chains, each with L cells indexed by s=0,…,L−1. Give each cell a distinct lower-place tag u and each chain a distinct upper-place tag b. More explicitly take the 3ML powers 1,K,…,K^(3ML−1) for the u's, the next 3M powers for the b's, and H=K^(3ML+3M), where K≥16. At cell s of chain b for pair ij put

    (s+1)H+u in color i,    (s+1)H+b−u in color j.

All entries are positive integers and m=2LM. Set t=2H. In any comparison of two triple sums, equality in every lower base-K place follows by successive reduction modulo K. The signed coefficients at any private place have magnitude at most six and at any chain place at most three. Consequently the differences of the multiplicities of the two vertices of each cell agree. Their common value, if positive, uses at least two slots on the left. With three slots on either side, a nontrivial difference must exchange exactly one whole cell for one other whole cell, leaving a common summand. Equality of the pair sums would require the same chain tag and the same s, so the triples have equal multisets. This proves B₃. The private tags of two different single vertices are distinct as signed basis vectors, hence t is outside A−A.

A difference of two pair sums equal to t has matching lower places. It therefore exchanges two whole cells on the same chain, with the positive cell exactly one index later. Conversely every adjacent pair of cells gives this difference. Hence rᵢⱼ=M(L−1), and the exact formula gives B(t)=3M(L−1)m. In fact every translated triple pair for this t has a common vertex, by the same whole-cell exchange argument.

The lower tags added to any vertex lie between 0 and H/K. Each color contains cells at both s=0 and s=L−1, so |Dᵢ−(L−1)H|≤H/K. Taking M→∞ with K→∞ proves both limits. The construction makes no restriction on the diameter as a function of m and gives no cubic-bounded infinite B₃ sequence.

## Exact numerical checks

The companion verify_macroscopic_shared.mjs uses only BigInt for endpoints, sums and the bound. It checks every unordered triple with repetition, excludes a single difference equal to t, computes all three pair-record counts, and enumerates every colored triple and its translate. The eight supplied cases include L=2,…,6 and color sizes through 24. At L=6, M=2, K=64 it exhausts 64,824 unordered triples and finds exactly 720 shared colored-triple translates at t. Run with node verify_macroscopic_shared.mjs.
