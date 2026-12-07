# A persistent origin atom on a sparse B₃ sequence

There exists an increasing sequence A with unique unordered triple sums with repetitions such that, for F_n(θ)=Σ_{a∈A_n}exp(2πiaθ), μ_n=|F_n|⁶dθ/n³, constants c,C>0 satisfy

* μ_n({||θ||≤C/n})≥c for all sufficiently large n;
* μ_n({||θ||≤C′/n³})→0 for every fixed C′>0;
* every weak subsequential limit μ of μ_n has μ({0})≥c.

One can force a_n/n³→∞ arbitrarily rapidly. Thus the bare presence of a sixth-moment atom at the principal phase, even with a uniform linear-in-rank bandwidth, does not force a positive cubic counting density. The cubic-scale concentration criterion in [MaximalFourierPhaseDimension.md](MaximalFourierPhaseDimension.md) distinguishes these two bandwidths.

## A block with pair-sum separation

Choose primes p_j in [4^j,2·4^j] for j≥2 using Bertrand's postulate. Their ratios stay between two and eight. For p=p_j>3, B=4p, and t=0,…,p−1 put

b_t=B²t+B[t²]_p+[t³]_p,

where brackets denote least nonnegative residue. These p points lie in [0,17p³]. All three digit sums in any triple are smaller than B. Equality of two triple sums yields equality of the first three power sums in F_p. Newton's identities recover all three elementary symmetric polynomials (p>3), hence the multiset of t's. The high parts h_t=Bt+[t²]_p have distinct unordered pair sums by the identical argument for two powers. Distinct unordered pair sums of b_t therefore differ by at least B−2(p−1)>2p.

Let H=⌊p/4⌋ and put c_t=⌊b_t/H⌋, r_t=b_t mod H. The coarse values c_t are a Sidon set of p distinct integers: equality of coarse pair sums forces the two native pair sums to differ by less than 2H, hence their native multisets coincide. The native singletons are separated as well (or pad a singleton equality by any fixed site).

## Grafting and the physical sparsity

Assume the old finite row is B₃, of height V. Choose an integer w>3V+3H+p¹⁰. Write c_max=max c_t. Use fresh sites T+w c_t+r_t with T=4(V+w c_max+H+1). Intervals [kT,kT+3 max(V,w c_max+H)] separate the fresh counts k in a triple equality. For equal counts, the residual old sums plus the fine digits are nonnegative and less than w, so the coarse sums are equal. For k≤2 the Sidon property of the coarse sites recovers the fresh multisets; now the old ones agree by padding. For k=3 the equality of total fine sums and coarse sums also equates the corresponding sums of b_t=Hc_t+r_t, and their full native B₃ property applies. Choose w as large as desired at every stage. This proves the ordinary B₃ claim.

Write M=p_j for the active stage. Its ranks at and beyond the first new point are comparable to M; the previous complete prime block has size at least M/8 and at least a fixed positive fraction of each such rank. Every translated interval of fixed length C′n³ meets o(n) sites of the row. Indeed all stages with p_i<√M total O(√M) sites by ratio growth; in each of the O(log M) remaining stages the site spacing is at least w_i−H_i>p_i¹⁰−H_i≫M³. By the two-sided principal-band estimate (or its second-moment upper proof with L=n³/C′) this implies the second conclusion.

## Sixth-moment mass at a finer physical resolution

Let g_K(θ)=|Σ_{v=0}^{K−1}exp(2πivθ)|²/K² for positive integer K. All its Fourier coefficients are nonnegative. If F is the full transform of a prefix and B′ is an already complete block in it, every coefficient of |F|⁶ dominates the corresponding coefficient of |F_{B′}|⁶. It suffices to lower-bound ∫g_K|F_{B′}|⁶ for K=H of the preceding complete block.

Its ordered triple multiplicity function r(s) is supported in at most 3c_max+1 coarse boxes, each in an interval of at most 3H integer sites. Indeed such a sum has the form 3T+w u+v with u≤3c_max and v≤3(H−1). The total multiplicity is p³. Parseval applied to the product of F_{B′}³ with the K-site Dirichlet kernel gives the exact identity

∫g_K |F_{B′}|⁶ = K^(−2) Σ_z (Σ_{v=0}^{K−1} r(z−v))².

The smoothed histogram on the right has total Kp³ and is supported on at most (3c_max+1)(3H+K) integer sites. Cauchy–Schwarz shows its normalized square sum is at least p⁶/[(3c_max+1)(3H+K)]. As c_max≤17p³/H and K=H, this is ≥c₀p³ with an absolute constant c₀>0. The preceding block has p comparable to n, so ∫g_K dμ_n≥c₁ independently of n. Triple uniqueness gives total μ_n mass at most 6. Outside ||θ||≤A/K the weight is at most 1/(4A²). Choose a fixed A sufficiently large to make this tail contribute less than c₁/2. Since K is comparable to n, the first conclusion follows. For every fixed closed neighborhood of zero, the same lower bound eventually applies; weak convergence and then decreasing neighborhoods give the asserted atom.

All estimates concern a sequence of sparse true B₃ rows; the original Erdős statement is unaffected.
