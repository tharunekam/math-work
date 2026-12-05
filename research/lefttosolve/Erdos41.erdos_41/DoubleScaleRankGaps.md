# A lower rank-gap law on two logarithmic scales

For an increasing positive B₃ sequence f suppose a n³≤f(n)≤D n³ for all sufficiently large n, with fixed a,D>0. Take a large integer K, select a dyadic rank scale N=2^k with K≤k<2K, and select an integer t with ceil(K/8)≤t≤floor(K/4). Put m=N/4^t (an integer). Choose a starting rank uniformly among N/2≤i≤N−m, after choosing k and t independently and uniformly. For all L≥1 satisfying L≤2^(K/8) and all sufficiently large K,

    Pr[f(i+m)−f(i) ≤ L (Nm)^(3/2)] ≤ C_(a,D) L^(2/3)/K.

In particular, for every η>0, at probability at least 1−η the actual rank increment exceeds c_(a,D,η) (KNm)^(3/2). For every sequence L_K=o(K^(3/2)) of nonnegative factors, the increment exceeds L_K(Nm)^(3/2) with probability tending to one. These statements use an absolute fraction of all available logarithmic choices of m at each N.

By [EffectiveRankFlattening.md](EffectiveRankFlattening.md) and m≤N^(7/8) on this band, the same random increment satisfies (f(i+m)−f(i))/(mN²)→0 in probability. The lower bound ranges strictly between the elementary m³ packing bound inside a single rank block and this upper scale. At a fixed N and m with m≤N/4 one also has the uniform lower-quantile estimate

    #{i in [N/2,N−m] : f(i+m)−f(i)≤H}/N ≤ C H^(2/3)/(Nm)

whenever H is a sufficiently large integer and H<aN³/8. This single-scale estimate is valid without averaging over t or k.

## The finite integer budget

Given a positive integer H, let P=A∩[1,H]. Choose any collection of disjoint half-open starting-rank shells [N/2,N) for which f(N/2)>H; the outer endpoints used below may include rank N. In each shell choose a fixed positive length m_N≤N/2 and let B_N count the starts i with i+m_N≤N and f(i+m_N)−f(i)≤H. Then, exactly,

    |P| Σ_N m_N B_N ≤ 2H+1.

For each counted i use every y=f(i), z=f(i+d) for 1≤d≤m_N, along with each x∈P. Then x<y<z, x≤H and z−y≤H, so x+y−z∈[−H,H]. Equality of the signed integer between two such triples implies equality of the three ordered entries by B₃. Within each shell the pair uniquely determines i,d, and the middle value y determines the shell. All the indicated choices are therefore distinct and use the same budget. Lower cubic density gives |P|≥c_D H^(1/3) for large H, immediately giving the single-scale assertion.

## The gain on a rectangular band

Round L upwards to a power of two B with L≤B<2L (allow B=1 when L=1), and consider the exact dyadic integer

    H=B N³/8^t = B (Nm)^(3/2).

The upper constraint on L implies H/N³≤2·2^(K/8)8^(−K/8)→0. Also H→∞ uniformly, and f(N/2)>H in every participating shell. For each fixed H there is at most one participating t at a given k. Apply the finite budget to the entire family with that H and divide by H. Each pair (k,t) with B_N short starts contributes at least

    c_D m_N B_N H^(−2/3) = c_D B^(−2/3) B_N/N

to the normalized sum, which is at most 3. The exponents log₂H=log₂B+3k−3t lie in an interval with O(K) integers, with absolute implied constant. Therefore Σ_(k,t) B_N/N ≤ C_D K B^(2/3). The number of pairs (k,t) is at least c K² and there are at least N/4 valid starting ranks in each shell for large K. Division gives the stated probability bound. Choosing L as a sufficiently small multiple of K^(3/2) proves the fixed-η statement, and the case of varying L below 1 follows by monotonicity.

This argument gives a finite count even when only a finite initial segment of f is available, provided it contains the displayed shells and supplies the required prefix lower bound. The simultaneous upper and lower laws still allow nonuniform rank profiles and do not rule out the unrestricted positive-liminf regime.

## Entropy of the actual shell histograms

On the same random (k,t) choose h=8^(−t), H=hN³, and divide the normalized value line into dyadic bins of width h. Let p_b be the fraction of the N/2 shell values f(i), N/2≤i<N, in bin b. Then

    E_(k,t) [h^(−2/3) Σ_b p_b²] ≤ C/K.

Indeed, with bin counts n_b and n=N/2, one has Σ n_b²=n+2Σ binom(n_b,2). Each distinct pair counted in one bin has distance at most H. For fixed H, all such unordered pairs across the participating shells, multiplied by the same |A∩[1,H]|≥c H^(1/3), use the common signed budget 2H+1. Thus their *total* number is at most C H^(2/3). The factor h^(−2/3)/n² equals exactly 4/H^(2/3), independent of the shell at this common H. The diagonal term contributes h^(−2/3)/n=2·4^t/N≤2^(1−K/2) on every grid. There are O(K) common H and at least cK² pairs (k,t). This proves the estimate.

Write H₁(p)=−Σ p_b log p_b and H₂(p)=−log Σ p_b², using natural logs. Jensen's inequality gives H₁≥H₂. Therefore for every fixed η>0 at probability at least 1−η,

    H₁(p) ≥ H₂(p) ≥ (2/3)log(1/h)+log K−C_(a,D,η).

At the other end the deficit log(1/h)−H₁(p) diverges in probability on the same grid, even uniformly in t once the outer scale k is fixed outside a zero-upper-Banach-density exceptional family for each fixed deficit threshold. To verify this last statement take any sequence of outer scales approaching a singular tangent μ, and any of the participating grids with h→0. A further subsequence of their shell probabilities converges weakly to some ν≤2μ supported on [0,D]. The measure ν is singular. Cover a compact set of ν-mass greater than 3/4 by a finite open union of s intervals of arbitrarily small total length w. Eventually their union contains more than 2/3 of the shell mass. The number of width-h bins meeting this union is at most w/h+2s. There are at most (D+2)/h occupied bins in all. Splitting the entropy according to the bins meeting the union, using the binary entropy bound log 2 and the maximum entropy on a finite number of bins, gives

    log(1/h)−H₁(p) ≥ (2/3)log(1/(w+2sh))−log 2−log(D+2)

for w+2sh<1. The right side can be made arbitrarily large by choosing w first. If a positive upper Banach density of outer exponents violated a given deficit along any grids whose *largest* permitted h tends to zero, their tangent empirical laws would again contradict stationary singularity. Here t≥K/8 and k≤2K, so the largest h is bounded by 8^(−k/16) on the band. This proves the asserted uniformity. The resulting entropy window is compatible with intermediate dimensions and does not decide the root.
