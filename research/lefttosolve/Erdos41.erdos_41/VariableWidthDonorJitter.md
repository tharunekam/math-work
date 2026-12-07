# Independent site-dependent perturbations of a true B₃ donor

Let A⊂ℕ be any ordinary B₃ set. At each site a∈A independently choose a nonnegative integer J_a<k_a. The widths k_a are arbitrary positive integers and the individual laws can differ. Assume a common constant D bounds every atom by D/k_a. Write X={a+J_a:a∈A}, retaining one copy at repeated physical positions.

Almost surely, simultaneously for all sufficiently large N and all Y⊂X∩[1,N] which contain no six distinct integers with equal three-term sums,

    |Y| = O_D(N^(1/4) (log N)^(1/2) + (N/K_N)^(1/3) + N^(1/6)),

where K_N is the minimum of N and all widths at original sites √N≤a≤N; an empty minimum can be set to N. In particular if k_a→∞ along A, then every such Y has o(N^(1/3)) sites. No growth rate, upper bound or monotonicity of the widths is required. A common-width donor version was derived separately on w48. The argument below treats one actual infinite random perturbation and also allows nonuniform laws.

## Finite options and small histogram bounds

An original B₃ donor has O(H^(1/3)) sites in [0,H] by packing its unordered three-sums in [0,3H]. Remove the O(N^(1/6)) sites before √N. All remaining origins relevant to [1,N] lie in [√N,N]. Set σ_a=min(k_a,N) and omit options a+d>N. Included offsets satisfy 0≤d<σ_a. This omission uses nonnegative shifts and loses no sampled site under consideration.

For L=N² give each retained option (a,a+d) exactly ceil(L Pr[J_a=d]) clones when its probability is positive. If a draw chooses such an option, choose a uniform one of its clones; if it lies out of range, choose none. Every clone has probability at most 1/L. Selections at distinct origins are independent, with at most one selected clone at each origin. In any clone subset U write u_{a,x} for its clone multiplicity at option (a,x) divided by L and b_a=Σ_x u_{a,x}. Then m=Σ_a b_a=|U|/L, b_a≤2 and u_{a,x}≤(D+1)/σ_a.

Uniformly in U, the unrestricted unsigned three-slot histogram of u is O_D(log(2N)) per integer target. The signed three-slot histogram with *distinct original anchors* has the same bound, as does a two-slot histogram with distinct anchors and any choices of signs. For a given old tuple, group by the largest of its widths σ_a, say h≤max σ_a<2h for dyadic h. Its original signed output must be within 2rh of the requested integer target for r slots. Fixing the other r−1 options, the largest-width option has at most one permitted value and contributes at most (D+1)/h. Summation over the other options contributes at most 2^(r−1). For each integer original output in this O(h)-length interval there are at most six ordered native triples for the unsigned sum, or two for a proper signed sum. For the latter, the B₃ equality recovered by transposing negative sites forces the negative site and positive unordered pair: distinct origins make cancellation impossible. Native two-site difference and sum have at most two ordered solutions when the origins are distinct. Sum the O_D(1) contribution per shell over O(log N) shells. The one-slot physical histogram is bounded by the same grouping. No equality of the individual jitter distributions is needed.

All alignments of two *distinct* anchors at the same physical position have total weighted mass O_D(log N), globally over positions. On the largest-width shell h their original nonzero difference has magnitude <2h and occurs at most once in each oriented order by the donor's Sidon property. The pair of independently weighted perturbed positions agrees with weight O_D(1/h), after summing over the common position. This gives O_D(1) per shell.

## Distinguishing original and physical repetitions

Let H have one edge per six-element clone support for which all original anchors are distinct, all physical positions are distinct, and the six physical positions admit a partition into triples of equal sum. As in IndependentRoundingContainerBarrier.md, let E=e(H[U])/L⁶. Cauchy–Schwarz on ordered physical sums gives at least m⁶/(3N) total weighted comparisons. The following list covers all the excluded comparisons, up to absolute factors for choices of slots.

1. If two slots on one side share an anchor, their aggregate weight is at most Σ_a b_a²≤2m. The third slot costs m. The unrestricted opposing unsigned triple costs O_D(log N). This gives O_D(m² log N).
2. Otherwise each side uses three distinct anchors. If exactly one anchor occurs on both sides, its pair of options costs O(m) in total. Choose one of the remaining four options freely with cost m. The last three have distinct anchors and must solve a fixed signed three-slot equation. The bound is O_D(m² log N).
3. For exactly two shared anchors, their two pairs cost O(m²). The two remaining anchors are distinct and satisfy a fixed signed difference, for O_D(m² log N).
4. If all three anchors are shared, fix the six roles and sum five options. The sixth is determined and its weight is at most (D+1)/K_N. The other five slots contribute at most O(m³) because each original anchor occurs once or twice and b_a≤2. The resulting cost is O_D(m³/K_N).
5. Finally, if all six anchors are distinct but two physical positions coincide, the two marked options cost O_D(log N) in total. For opposite-side repetition, cancel the two equal positions, pay m for one additional option and use the signed three-slot estimate. For same-side repetition, pay m for its third partner and use the unrestricted opposing unsigned convolution. The error is O_D(m log² N).

Thus for positive absolute constants depending at most on D,

    E ≥ c m⁶/N − C_D(m² log N + m³/K_N + m log² N).

Each surviving ordered comparison has at most 720 versions per simple support. All bounds apply to arbitrary per-option clone subsets.

## Quantitative container and probability estimates

Put Z=log(2N) and M=A[(N Z²)^(1/4)+(N/K_N)^(1/3)]. As above, the maximum j-codegrees are bounded by C_D L⁴ m Z for j=2 and C_D L^(6−j) Z for every j=3,…,6. Distinctness of all free original anchors permits the proper signed estimate. The case j=6 has degree at most one.

At E≥E₀=κ M⁶/N, a small fixed κ and a large fixed A give m=O_D((NE)^(1/6)). Indeed, above a constant multiple of M, each error in the preceding lower bound is smaller than a fixed fraction of m⁶/N; below that multiple the desired inequality follows from E≥E₀. Every container with E≤E₀ has m≤M after fixing κ small and A large. As soon as E>0, m≥1/L. The total E is polynomially bounded, for example by the sum of the unrestricted ordered comparisons.

In Saxton–Thomason's variable-parameter container theorem choose

    Lτ=C_D max(m² Z/E,(m Z/E)^(1/5)).

The average induced degree is 6L⁵ E/m. For j≥3 the fifth root controls every required power since mZ/E=O_D(NZ/M⁵)=o(1); the first term controls j=2. The preceding lower bound also gives m² Z/E=O_D(N Z/M⁴)=o(1). Consequently τ<1/2 and log(1/τ)=O_D(log N). The entropy contribution before this logarithm is at most O_D(Z sqrt(N/E)+N^(1/5)Z^(1/5)). Summing over the geometrically increasing edge thresholds of Theorem 6.3 yields

    log(number of containers) = O_D((N/M³) Z² + N^(1/5) Z^(11/5)).

The second term is o(M) and increasing A makes the first term an arbitrarily small multiple of M. Each container has expected selected sample at most M; its selected size is a sum of independent Bernoulli variables indexed by origins, even if the weights differ. Chernoff and the union bound give probability ≤exp(−cM) of having more than C M compatible sites. Select one witness anchor and its sampled clone for each physical site in Y: different physical sites necessarily have different anchors. Their clones constitute an independent set of H. The probabilities are summable over every integer N, so the asserted simultaneous statement follows.

The underlying container theorem is [Saxton and Thomason, *Hypergraph containers*, section 6, Theorem 6.3](https://api.repository.cam.ac.uk/server/api/core/bitstreams/4e7af37c-3833-4daf-89c9-b854b7bcc62e/content). The uniform-width origin/position error decomposition is due to the parallel worker's finite donor calculation. Here the largest-width grouping, unbounded-perturbation truncation and per-option clone sampling make it valid for non-identically distributed independent perturbations of one infinite set.

## Dependence required by a surviving large row

Let P be the product of the prescribed offset marginals up to N and let Q be any joint law with those marginals. Suppose K_N→∞ and let G be the event that a six-distinct-free subrow of at least c N^(1/3) physical sites survives. Under P, ignoring the O(N^(1/6)) early origins, the preceding containers and the full binomial tail give

    −log P(G) ≳_c N^(1/3) log(N^(1/3)/M).

Indeed each container has mean at most M=o(N^(1/3)), and the logarithmic count of containers is O(M). Under any Q with Q(G)≥q>0, the data-processing inequality for the binary event (or log-sum inequality) gives D(Q‖P)≥q log(1/P(G))−log 2. This is a lower bound on total correlation when P is the product of Q's actual marginals. It distinguishes a highly correlated repair from independent rounding; it does not exclude such a repair.

The argument in this note is a mathematical proof. The accompanying finite audit uses actual B₃ donors with genuinely different jitter widths, partial option measures, repeated physical positions and independent offset copies in the Cauchy expansion.
