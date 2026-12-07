# Physical prime identities, mixing entropy and linear total correlation

Suppose the ordinary totient-ratio CDF has a finite positive derivative at an interior point. Use logarithmic coordinates y=−log x, a fixed bounded interval I of positive length, h↓0, Y=1/h and H=log Y. Let Q be the complete ordinary prime prefix through Y conditional on the full sum lying in y+hI. Put c=30/43 and let Π be a Poisson process on (c,1) with intensity du/u. Define

    T = sum_{u in Π}(1−u) − max_{u in Π}(1−u),

with maximum zero on the empty process. Let M_K be mixtures of at most K arbitrary products of the individual prime bits. Then for fixed κ≥0, and even if K≤exp((κ+o(1))H),

    liminf inf_{P in M_K} TV(Q,P) ≥ Pr(T>κ).                             (1)

In particular every finite κ leaves a strictly positive error, and any sequence with vanishing TV has log K/H→∞. This conclusion concerns factorized comparison laws; the earlier prefix-entropy paper already treated the narrower class of lists of possible complete configurations.

For arbitrary countably many independent components, vanishing TV implies

    liminf Entropy(mixing weights)/H ≥ E T
        = (1+c) log(1/c) − 2(1−c) = 0.0065162694… .                     (2)

The actual total correlation of all individual prefix bits satisfies

    liminf D(Q || product_p Q_p)/H ≥ E[ 1_{N≥2} T/(N−1) ]
        ≥ c[(log(1/c))²/2 − log(1/c) + 1−c] = 0.0049701150… ,           (3)

where N=|Π| and the expression is zero when N<2. These are lower bounds, conditional on the putative derivative. The actual proof of the original conjecture remains open.

## One finite collection of singleton bands

Select k≥2 separated bands (a_i,b_i) in (c,1), in increasing order, and the sector where each contains exactly one prime. Let t=(p_1,…,p_k) be their identities and z the entire complementary prefix mask. The same estimates apply to any further restriction of this sector. Retain the part of the true hit with the omitted log tail at most h, losing o(1) conditioned probability by the earlier conditional prime process estimate. Call the resulting prefix subprobability η. The hit probability is asymptotic to a positive constant times h. Independence before conditioning, with μ₀ the ordinary law of z, gives

    η(z,t) ≤ C μ₀(z) Y^{1−sum a_i}.

Only z with its log sum within C_k Y^(−a_1) of y can occur. Their total μ₀-probability is O(Y^(−a_1)): impose no primes in the k bands and omitted tail at most h in the unconditioned Euler product. These two independent events together have probability bounded below away from zero (Mertens and the ordinary mean tail bound). The resulting full sum lies within O(Y^(−a_1)) of y, a set with mass O(Y^(−a_1)) by finite differentiation. This localization supplies the contribution a_1 in β below.

For fixed z and all but p_i, the required interval for w(p_i)=log(p_i/(p_i−1)) has length O(h); w has derivative −1/[p(p−1)]. At most D_i≤C(1+hY^(2b_i)) integers are eligible. Let S_z be the feasible set of tuples. In one independent comparison component, denote the complementary distribution by v(z) and the singleton submarginals by u_i(p_i). For fixed z generalized Hölder gives

    sum_{t in S_z} product_i u_i(p_i)^((k−1)/k)
        ≤ product_i (sum_{t in S_z} product_{j≠i} u_j(p_j))^(1/k)
        ≤ (product_i D_i)^(1/k).

Apply Hölder once more to the z-sum of μ₀(z)^(1/k) v(z)^((k−1)/k), restricted to its localized set. Thus for the full comparison product P₀,

    sum η^(1/k) P₀^((k−1)/k) ≤ C exp(−β H/k),
    β = sum_i (1+a_i−2b_i) − (1−a_1).                                   (4)

Subadditivity of the fractional power and sum_l λ_l^((k−1)/k)≤K^(1/k) give the same bound times K^(1/k) for a K-component mixture. Pointwise min is dominated by that fractional product. For β>κ the whole selected subprobability therefore has vanishing overlap with the mixture in (1). Unnormalized subsets of the mixing weights satisfy the same estimate.

## Finite partitions and the continuum limits

Use an arbitrarily fine *fixed* family of separated bands in (c,1). The conditional count vector converges to independent Poisson counts by the earlier prime-process theorem, source e342fdcc071b376ce7fb7de46fe0d52f93bb8415. In each occupancy pattern in which every band contains zero or one mark, apply (4) to its occupied bands. Because we take h→0 first, the number of patterns is finite. Refine afterwards, leaving missed intensity tending to zero. The limiting chance of a collision or a missed mark tends to zero, and β converges to T on each finite simple configuration with at least two marks. A strict threshold T>κ permits a positive margin before passing to the limit. This proves (1), including the case κ=0. For any finite κ, arbitrarily many points in an interior subinterval have positive Poisson probability and force T>κ.

Sort countable component weights decreasingly. For any t>0 the components of weight at least exp(−tH) form a submixture with at most exp(tH) entries. Equation (4) and the partition argument imply that if TV tends to zero the remaining total weight has lower limit at least Pr(T>t). Integrate the tail of the self-information −log λ/H by Fatou. For the Poisson mean in (2), sum (1−u) over points with at least one earlier point. Its expectation is the integral of (1−u)(1−c/u)du/u from c to 1. This gives the exact constant.

For (3) let P₀ be any product, in particular the product of the actual marginals. In one fixed pattern of limiting mass q>0, normalize its retained subprobability η to a law R. Equation (4) and Jensen's inequality for the logarithm (equivalently KL≥Rényi divergence of order 1/k) give

    D(R||P₀) ≥ β H/(k−1) − O_q(1).

For patterns with β≤0 use nonnegativity. When Q is decomposed into these finitely many subprobabilities and the remainder, the weighted average of their normalized divergences is at most D(Q||P₀) plus the entropy of the finite component label. This holds even though a tail event used to define a subprobability need not be prefix measurable. Hence after h→0 and mesh refinement we obtain (3) by nonnegativity and Fatou, taking a sequence of increasingly complete subdivisions. For N=2 the term alone equals c times the integral of (1−u)log(u/c)du/u over (c,1). Evaluating the integral gives the explicit last lower bound. In contrast with the earlier total-correlation estimate of order log H, this uses the identities of the primes and conditioning at physical window width h.
