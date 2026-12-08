# Uniformity in the odd characteristic for exponential-order avoiders

There is an absolute c>0 such that for all sufficiently large k, every graph avoiding a clique and independent set of size k with N≥2^(k/3) satisfies, for every odd-characteristic field of characteristic p,

    fitting rank ≥ c k log₂ k / (p³ log₂ p).

The fitting matrix must agree with adjacency in both directions off the diagonal. Its diagonal is arbitrary. In particular, every odd prime admitting a fit of rank O(k) must satisfy p≥c′(log k/log log k)^(1/3), where c′ can depend on the bound implicit in O(k). This quantifies the earlier fixed-prime conclusion. It also applies without the near-maximum hypothesis in the companion rank-gap result.

## A rectangle with an absolute constant

Take nonempty sets A,B in F_p^r whose dot products all belong to {0,1}. If r≥16 then each contains a subset on which all cross products are equal, and both retained fractions are at least

    2^[−C p³ (log₂ p) r/log₂ r]

for one absolute C. The proof adapts the difference-spectrum method of Bhowmick, Dvir and Lovett, Section 7. We give the parameter tracking since their corollary for fixed modulus leaves the modulus dependence implicit. Write χ(a,b)=exp(2πi(a·b)/p), f(a)=E_{b∈B}χ(a,b), and ε₀=1/2. Every original a satisfies |f(a)|≥cos(π/p)≥1/2 by the midpoint bound for the segment from 1 to exp(2πi/p).

Put L=floor((log₂ r)/2)≥2, K=p^(r/L), M=1+ceil(r log₂ p), and start with A₀=A. At stage i suppose |f(a)|≥ε_i on A_i and put ε_{i+1}=ε_i²/2. Choose complex unit scalars u_a for which u_a f(a)=|f(a)|. Cauchy–Schwarz and expansion give

    ε_i² ≤ E_b |E_a u_a χ(a,b)|² ≤ E_{a,a′}|f(a−a′)|.

Therefore at least an ε_{i+1} fraction of ordered pairs have |f(a−a′)|≥ε_{i+1}. Group the differences of such pairs by dyadic intervals [T,2T) of their representation multiplicity among *all* ordered pairs. There are at most M such intervals because |A_i|≤p^r. Select a bucket carrying a fraction P_i≥ε_{i+1}/M of all pairs, and call its set of differences A_{i+1}. If all of the first L steps grew by a factor strictly larger than K, then |A_L|>K^L |A₀|≥p^r, which is impossible. Let j<L be a step with |A_{j+1}|≤K|A_j|.

Set Q=max(2,K,M/ε_{j+1}). The Balog–Szemerédi–Gowers difference form (BDL, Theorem 7.11) applied to A_j and the small set A_{j+1} gives X⊆A_j with |X|≥Q^(−O(1))|A_j| and |X−X|≤Q^O(1)|X|, with absolute constants. The Plünnecke–Ruzsa sum-difference inequality gives |X+X|≤Q^O(1)|X|. The bounded-torsion theorem of Gowers–Green–Manners–Tao now covers X by Q^O(p³) cosets of a subgroup of order at most |X|. Some coset captures X′ with |X′|≥Q^(−O(p³))|A_j|, and its linear span H has size at most p|X|≤p|A_j|. This is the only place where the p³ exponent enters.

Let μ be the probability distribution on H* of the linear functional z↦z·b for uniform b∈B. Finite character orthogonality gives sum_{z∈H}|f(z)|²=|H| sum_λ μ(λ)²≤|H| max_λ μ(λ). Since X′⊂A_j, this is at least |X′|ε_j². Thus a fraction at least |X′|ε_j²/|H| of B induces one functional λ on H. Choosing its largest value class on X′ loses at most a further factor p. The resulting rectangle in A_j×B has both relative side sizes at least Q^(−O(p³)) ε_j²/p.

To lift one step back, if a fraction α of A_{i+1} remains, the multiplicities in its bucket lie between T and 2T. At least an αP_i/2 fraction of ordered pairs of A_i have difference in the retained subset. Averaging selects an anchor a′ for which that same fraction of a qualifies. All these differences have one common dot product with all the retained b's. Pass to a largest common value of a′·b, retaining at least a 1/p fraction of those b's. The lifted a's and b's form a constant rectangle. Iterating to i=0 costs on the A side at most j log₂(2M)+sum_{i<j} log₂(1/ε_{i+1}) in logarithmic size, and at most j log₂p on the B side.

Here log₂(1/ε_i)=2^(i+1)−1, so the sum is O(2^L)=O(sqrt r). Also log₂K=r log₂p/L, and log₂Q≤O(r log₂p/log₂r + log₂M + sqrt r). The base and lifting costs together are bounded by C p³ (log₂p) r/log₂r with absolute C. This holds even when the asserted fraction is tiny. Bounded dimensions can be included by enlarging the constant, or treated by one selected row and one product-value class.

## Passing to a Ramsey graph

Apply the twelve-level graph extraction and elementary leaf-clique argument of [PR 498](https://github.com/tharunekam/math-work/pull/498). To recall its hypotheses, delete at most r²+r non-Boolean diagonal entries. On the larger Boolean diagonal class the ordinary adjacency or the complement has prime-field rank at most r+1. All its induced subgraphs inherit the upper bound. Trim equal full rows (each class is independent of size at most k−1), split representatives in two, and use their row/column factor vectors for the rectangle lemma. For a symmetric ordinary matrix distinct full rows also force distinct full columns; the lists on each side are sets. This gives two disjoint constant-linked children, each of relative size at least 1/[3(k−1)2^F], where F=C p³ log₂(p)(r+1)/log₂(r+3).

Twelve binary splittings yield 4096 cograph leaves and at least 64 mutually joined leaves of the same color. Each leaf of size at least 2^(k/8) contains a clique of the prescribed color of order ceil(k/64), by the binomial Ramsey upper bound and the opposite-color k-avoidance. This contradicts avoidance. If r≥k² there is already more than the desired rank. Otherwise discarding polynomially many vertices and taking a larger Boolean class retain order at least 2^(k/4) for large k. It follows that F+log₂(3(k−1))≥k/96. Finally r=Ω(k) uniformly: on the same Boolean adjacency matrix of rank at most r+1, at most 2^(r+1) distinct rows occur since a nonsingular set of determining columns separates them, and each row multiplicity is at most k−1. Inserting log₂(r+3)≥c log₂ k proves the assertion. This argument is independent of the exact Ramsey limit.

## Sources

- A. Bhowmick, Z. Dvir, and S. Lovett, *New Bounds for Matching Vector Families*, Sections 6–7 and Theorem 7.11, [author’s PDF](https://www.cs.princeton.edu/~zdvir/papers/BDL12.pdf).
- W. T. Gowers, B. Green, F. Manners, and T. Tao, *Marton's conjecture in abelian groups with bounded torsion*, Theorem 1.1, [published paper](https://doi.org/10.5802/afst.1839).
- Z. Hunter, A. Milojević, B. Sudakov and I. Tomon, *Disjoint pairs in set systems and combinatorics of low rank matrices*, Theorem 3.7, [paper](https://arxiv.org/abs/2411.13510).
