# How often must dyadic Sidon blocks share binary valuations?

Let A be an infinite Sidon set of positive integers. Write
P(m) = |A ∩ [1, 2^m)| and B_j = A ∩ [2^j, 2^(j+1)).
For each j let V_j consist of v₂(y − x) over x < y in B_j. All its elements are less than j. The argument gives a necessary condition for the full Erdős 1191(ii) target, including sets with irregular block sizes.

## A power loss for bounded overlap

Suppose each integer occurs in at most L of the sets V_j. Then

    liminf_{m→∞} log₂ P(m) / m ≤ L / (1 + 2L).

For a finite set B, projection to the binary digits indexed by its represented valuations is injective. If x < y, the first differing bit of x and y is exactly v₂(y − x). Consequently log₂ |B_j| ≤ |V_j| for nonempty blocks. Counting pairs (j,v) gives ∑_{0≤j<m} |V_j| ≤ Lm.

The Sidon property gives a separate prefix bound. Distinct unordered pairs of distinct elements give distinct positive differences. Hence binom(P(m),2) ≤ 2^m − 1 and P(m) ≤ 1 + 2^((m+1)/2).

Write s for the liminf. This prefix bound gives s ≤ 1/2. If s > 0, choose 0 < α < s and 0 < β < 2α. For all sufficiently large m, P(m) ≥ 2^(αm). Set m' = floor(βm). The prefix bound gives P(m') = o(2^(αm)). Among the blocks indexed by m' ≤ j < m, one therefore has size at least 2^(αm)/(2m), so it uses at least αm − log₂(2m) different valuations.

Starting at m₀ = m, take mᵢ₊₁ = floor(βmᵢ). For each of the first h disjoint index windows choose one such block. For fixed h all mᵢ tend to infinity with m. Summing, dividing by m and taking the limit gives

    L ≥ α(1 + β + … + β^(h−1)).

Let h tend to infinity, then β increase to 2α. This yields L ≥ α/(1−2α). Letting α increase to s proves the bound. The case s = 0 is immediate.

## A quantitative condition at prize density

Suppose P(m) ≥ b · 2^(m/2)/m^c for all sufficiently large m, with b,c > 0. This follows from positive liminf in the registered theorem by evaluating at 2^m, removing at most the endpoint and absorbing the fixed change of logarithm base. For every 0 ≤ θ < 1/2, there are constants a,b' > 0 such that, for every sufficiently large m, at least a·m distinct levels v in [θm,m) each occur in at least b'·m/log₂ m blocks B_j with j < m.

Choose 2θ < γ < 1 and ε > 0. Set D = ceil((2c+ε) log₂ m). In any D-block window [j−D,j) ending at γm ≤ j ≤ m, the Sidon prefix estimate gives

    P(j−D) ≤ 1 + √2 · 2^(j/2) · m^(−c−ε/2).

For all sufficiently large m this is at most P(j)/2, uniformly over those j. Some block in the window therefore contains at least b·2^(j/2)/(2Dm^c) points and represents at least j/2 − O(log m) valuation levels. At most ceil(θm) of these are below θm. The block represents at least δm levels in [θm,m), where one may take δ = (γ/2−θ)/2.

Pack t = floor((1−γ)m/D) such disjoint windows into [γm,m). The t selected blocks generate at least δmt incidences with high levels. There are at most m levels and each occurs in at most t selected blocks. If fewer than δm/2 levels occurred in at least δt/2 blocks, the total would be strictly below δmt. This proves the claim.

In particular, certifying disjointness of positive differences solely by v₂ and a fixed number of low bits of their odd part cannot establish the root using dyadic blocks: at each v there are only a bounded number of such signatures to assign. Any construction using that kind of certificate up to scale 2^m needs a number of signatures per high level of order at least m/log m on a positive proportion of levels. Actual differences can remain distinct while their valuations agree.

## Almost all low levels recur

There is a stronger conclusion for the low levels in the same t selected blocks. For any fixed 0 < θ < γ/2 and 0 < η < 1, all but O(log m / η) of the first floor(θm) levels occur in at least (1−η)t of these blocks.

To see this, take one chosen block of diameter less than N = 2^i, cardinality n, and let q = 2^v with v = floor(θm). For large m the selected block has i ≥ γm − D, hence q ≤ √N. Put n_r = |B_i ∩ (r mod q)|. The positive differences formed within a residue class are multiples of q, and the Sidon property makes them distinct across all classes. Their total number is at most (N−1)/q. If R residue classes are occupied, Cauchy–Schwarz gives

    n² ≤ R · ∑ n_r² ≤ R · (n + 2N/q).

The earlier window bound gives n ≥ √N / m^K for some fixed K, and the Sidon bound gives n ≤ 1 + √(2N). Thus R ≥ C·q/m^(2K) for an absolute constant C > 0 and all large m. Representatives of distinct residue classes differ first at some bit below v, so the same binary projection bound gives R ≤ 2^|V_i ∩ [0,v)|. At most O(log m) of the first v levels are absent from any chosen block. Summed across t blocks, the total number of missing incidences is O(t log m). At most O(log m / η) levels can be absent from more than ηt of the blocks.

The finite separation lemmas are in `ValuationSeparation.lean`. The prefix and limiting arguments above are mathematical proofs on paper. The existence of a set A at the required density is open.
