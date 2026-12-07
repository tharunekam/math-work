# Overshoots under stratified sparse random rounding

Fix a>0. Partition the positive integers into consecutive blocks I_j so that for i→∞ the length of its block is asymptotic to a⁻¹ sqrt(i/log i). One may start each successive block at b and choose its length to be the largest of 1 and floor(a⁻¹ sqrt(b/log(max(b,2)))). Choose one point in every block, uniformly within each block, to form A. For the independent version the choices of different blocks are independent. Then, for any η>0, there exists ε>0 such that almost surely, for every sufficiently large dyadic N, at least N^(1−η) integers n in [N,2N] satisfy

    r_A(n) > (πa²+ε) log n.

The assertion also holds under the following local dependence hypothesis. There is 0<κ≤1/2 such that for every fixed 0<δ<1/4 and all large dyadic N, the family of blocks meeting [δN,2N] is m_N-dependent in block index with m_N≤N^(1/2−κ). This means that any two subfamilies at index distance strictly greater than m_N generate independent sigma-algebras. In this bulk region the joint probability of any prescribed point choices in at most four distinct blocks is bounded by N^o(1) times the product of the inverse block lengths, uniformly over choices. Uniform individual marginals are retained. Independent variables satisfy these hypotheses with m_N=0.

The count |A∩[1,x]| differs from Σ_{i≤x} 1/|I(i)| by at most 1, because completed blocks cancel. Thus every outcome has |A∩[1,x]|∼2a√(x log x). If r_A(n)/log n has a finite limit, it must equal πa². Indeed partial summation gives Σ_{a∈A} exp(−ta)∼a√π sqrt(log(1/t)/t), whereas r_A(n)∼c log n implies that the square of this series is ∼c log(1/t)/t. The case of a hypothesized zero limit is excluded by the same Abelian bound. The proposition therefore excludes full convergence almost surely for this class of laws.

## Poisson estimate in the bulk

For n∈[N,2N], count the unordered central pairs x+y=n with δn≤x≤(1/2−δ)n. Call the count U_n. End blocks of these edges are distinct and separated by order N/L blocks, where L=sqrt(N/log N). All relevant block lengths are comparable to L, with constants depending on δ,a. In particular the two endpoint variables are independent under the local hypothesis for large N. Riemann summation gives the mean uniformly:

    E U_n = (β_δ+o(1)) log n,
    β_δ = a² ∫_{δ}^{1/2−δ} dt / sqrt(t(1−t)).

The constants β_δ increase to β=πa²/2 as δ↓0.

For one target color n, or two distinct colors n,n′ simultaneously, index events by a color and an ordered pair of blocks able to carry a central edge of that color, the first block holding the smaller summand. A given block pair and color can supply at most one edge because exactly one point is chosen in each block. For fixed color, each bulk block has O(1) possible partners: reflect the block about the target and use comparability of lengths. There are O(N/L) events and each has probability O(1/L). Give an event the neighborhood of events with at least one block within index distance m_N of one of its endpoints; this has size O(m_N+1). Outside that neighborhood the family of all indicators is independent of that event by family-wise m_N-dependence.

For distinct events in the neighborhood, if two blocks coincide then two different colors cannot both occur on the same chosen pair, and a fixed color has only one indicator for this pair. If exactly one block is shared, the three chosen points satisfying the two edge equations have O(L) possible triples; the joint-mass hypothesis bounds the probability by N^o(1)/L². With four distinct blocks there are O(L²) possible quadruples, with the same probability bound. This also covers overlap involving the opposite endpoint role at different colors. Apply the process-level Poisson approximation theorem of Arratia, Goldstein and Gordon, Theorem 2, to all the indicators, then map the process to its sums in each of the two color classes. The b₃ term vanishes; b₁+b₂=O((N/L)(m_N+1)N^o(1)/L²)=N^(−κ+o(1)). Thus (U_n,U_n′) is within N^(−κ+o(1)) total variation of independent Poisson variables with its respective true marginal means. The same bound holds for each individual color. In the independent-block case the unabsorbed bound is O((log N)^(3/2)/√N).

## Extreme values

Choose 0<α<min(κ/2,η). For sufficiently small fixed δ>0 and q>β sufficiently close to β, the Poisson rate q log(q/β_δ)−q+β_δ is strictly below α. Uniformly across the dyadic band, the Poisson probability at the single integer ceil(q log(2N)) is at least N^(−α+o(1)) by Stirling’s formula. Since α<κ, the Poisson approximation error is negligible. Let Z count targets with U_n≥ceil(q log(2N)). Its expectation is at least N^(1−α+o(1)). For distinct targets their event covariance is O(N^(−κ+o(1))) by the two-color approximation and the individual estimates. Thus Var Z=O(N)+N^(2−κ+o(1)). Chebyshev bounds P(Z<EZ/2) by N^(−1+2α+o(1))+N^(−κ+2α+o(1)), summable over dyadic N. Borel–Cantelli yields the stated count of overshoots, since r_A(n)≥2U_n and 2q>πa². The result concerns almost-sure behavior; it does not rule out exceptional deterministic outcomes of zero probability.

R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The Chen–Stein Method*, Annals of Probability 17 (1989), 9–25, Theorem 2. https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf
