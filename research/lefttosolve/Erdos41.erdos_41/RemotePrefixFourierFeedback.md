# Maximal Fourier feedback from a remote rank prefix

Let a_i be an increasing nonnegative integer B₃ row, and set Z_m=m^(−1/2)Σ_(i≤m)e(a_i θ). Fix a complex-valued function g of two real variables with bounded first, second and third derivatives; g itself may be bounded as well. For M,H≥1,

    Σ_(|k|≥H) max_(1≤m≤M) |widehat(g(Z_m))(k)|²
      ≤ C_g (1+log(2M))² H^(−4) Σ_(s=1,2,4,…≤M) (1+a_(min(2s,M)))⁴.

In particular, under a_i≤D i³ every N≥2 and 1≤M≤N satisfy

    Σ_(N≤n<2N) max_(1≤m≤M) |widehat(g(Z_m))(a_(n+1))|²
      ≤ C_(g,D)(1+log(2M))² (M/N)^12.                       (1)

The maximizing prefix can be selected separately for each output frequency; it need not vary monotonically. Fixed independent global rotations of all Fourier coefficients, and a subsequent independent uniform rotation averaged in the predictor, obey the same estimate with the same derivative norms. The conclusion uses distinct frequencies and the B₃ sixth moment. It does not posit independence between overlapping prefixes.

## Prefix increments and their second angular derivatives

On a dyadic rank interval s≤l≤m≤min(2s,M)=v use A=1+a_v. For 0≤j≤2, the exact sixth-moment bound on the common B₃ set gives

    ||∂^j Z_m||₆ ≤ C A^j,    ||∂^j(Z_m−Z_l)||₆ ≤ C A^j sqrt((m−l)/s).

Indeed the coefficient squared norm of Z_m−Z_l is 2(1−sqrt(l/m))≤2(m−l)/s and each differentiation multiplies the site coefficient by 2πi a_i. For T_m=g(Z_m), the chain rule ∂²T_m=D²g(Z_m)[Z'_m,Z'_m]+Dg(Z_m)[Z''_m] consequently gives

    ||∂²T_m||₂ ≤ C_g A²,    ||∂²(T_m−T_l)||₂ ≤ C_g A² sqrt((m−l)/s).

For the term where the Hessian varies, use its Lipschitz constant times |Z_m−Z_l||Z'_m|². This is a product of three L⁶ factors. The terms where a derivative of Z varies have at most two other factors, and the difference of gradients is treated in the same way. This establishes the stated L² estimates without higher moments.

## A maximal estimate on Fourier coefficients

Within each dyadic rank interval, connect the starting point to each admissible integer m by the binary refinement of an interval of at most s rank steps. A rank on the refinement grid connects to its parent on the preceding coarser grid. At each level the sum of parent/child rank distances is O(s), and the number of levels is O(1+log(2s)). One can perform the construction on [s,2s], extending T_m by T_v if the last interval is clipped. For every target frequency select any m maximizing the desired absolute coefficient. Telescope from T_s through its selected chain, take absolute values, then apply Minkowski in ℓ² over the target frequencies. At each level the squared norm is bounded by the sum, over all edges (l,m) at that level, of the squared projected L² norms of T_m−T_l. This follows even for arbitrary selections by grouping the chosen frequencies by edge and enlarging each group to all frequencies |k|≥H. Plancherel after two derivatives bounds this by

    (2πH)^(−4) Σ_edges ||∂²(T_m−T_l)||₂² ≤ C_g H^(−4) A⁴.

The starting term obeys the same bound. Summing square roots over levels, then squaring, gives C_g (1+log(2s))² H^(−4) A⁴ on each rank interval. The maximum over the dyadic rank intervals squared is at most the sum of their respective squared maxima. This proves the first estimate.

The n distinct output frequencies a_(n+1) in (1) obey H≳N³ by ordinary triple-sum packing: binom(N+2,3) distinct unordered sums of the first N sites fit in [0,3a_N]. With a_v≤D(2s)³ the dyadic sum of A⁴ is O_D(M^12). These observations give (1), adjusting constants for the first few ranks.

## Consequences for a nested angular predictor

For any cutoff M(n)=o(n/(log(2n))^(1/6)) the sum up to X of the squared optimal correlations with m≤M(n) is o(log X). Indeed on each dyadic n-block use its maximal cutoff and (1), which tends to zero per block; bounded initial blocks do not affect the conclusion. If M(n)≤C n/(log(2n))^(1/4+ε), ε>0, the squared optimal correlations are summable over *all* n, since the j-th dyadic block is O(j^(−1−12ε)). At exponent exactly 1/4 the partial sum is O(log log X).

Consequently an Ω(log X) squared feedback from a fixed smooth function of the current prefix, as in the nested radial Stein test, cannot be supplied by this same function evaluated at an optimally chosen remote prefix within the preceding cutoffs. The bound also applies to any fixed finite list of smooth predictors. No estimate in (1) prevents the feedback from arising at comparable ranks.

For general integer B_h rows with a_i≤D i^h, h≥2, the corresponding maximal bound has exponent 2h(h−1) in place of 12 for functions with bounded derivatives through order h. Differentiate g(Z_m) up to order h−1. The chain rule for a difference uses at most h factors: either one differentiated input factor varies, or the outer derivative varies and contributes one undifferentiated input difference. In every term exactly one such factor can be bounded by sqrt((m−l)/s) times its frequency-power cost. Hölder with L^(2h) controls the product in L² and B_h gives this norm uniformly for each input derivative. Plancherel supplies H^(−2(h−1)), and the rank-diameter ratio then contributes the stated power. The log thresholds become little-o at exponent 1/(h(h−1)) for sublogarithmic squared feedback, and any exponent larger than 3/(2h(h−1)) for summability over all output ranks.
