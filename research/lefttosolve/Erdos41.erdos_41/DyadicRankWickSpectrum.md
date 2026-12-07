# Frequency concentration and rank separation for the B_h Wick components

Suppose a_1<a_2<... are positive integer sites of a B_h row, with a_i<=D i^h for every sufficiently large i. Increasing D for the finite initial ranks, assume the bound everywhere. For an octave [n,2n) put Z_n(theta)=n^(−1/2)sum e(a_i theta), with Haar probability in theta. The same estimates apply to prefixes [1,n]. Let p+q=k in [1,h]. The finite degree-k (p,q) multilinear Wick component and every weak limit of its arithmetic Fourier-energy measures satisfy the following small-frequency mass bound:

    squared Fourier mass in any physical interval I  <= C_(D,h) |I|^(k/h),

with physical frequency normalized by n^h. For the finite discrete statement there is an additive lattice-unit correction inside the width and an o(1) error for the usual polynomial representative. Between octaves m<n, the arithmetic scalar product against a preceding fixed polynomial of degree <=h or a fixed Lipschitz function of Z_m is O_(D,h,test)((m/n)^(k/2)) for the multilinear finite representative. The bound passes to ordinary joint weak limits whenever the test products are uniformly integrable, in particular for polynomial degrees whose sum with k is strictly less than 2h, and for Lipschitz tests when h≥2. For critical-degree products, the arithmetic scalar-product limit and the covariance of the ordinary weak law can differ. This shows exponential decorrelation for these particular observables on the logarithmic rank axis, without asserting full path mixing.

## The physical interval bound

Take ordered records of k pairwise distinct sites with fixed signs, all drawn from the younger octave, and signed sum in an arbitrary interval of length H in integer coordinates. Put H'=max(1,H); for H'<=n^h there are >=c_(D,h)(H')^(1/h) initial sites of the full row lying in [0,H'], apart from a possible bounded small-width exception. For each record append h−k distinct new positive sites drawn from this pool, avoiding the original k sites. At large H' this supplies at least c(H')^((h−k)/h) ordered completions. Every completed signed record has disjoint positive and negative supports and its output belongs to an interval of length <=(h−k+1)H'. Above each given output there are at most h!² ordered completions: cross-add the negative sites of the other record to obtain an equality of h positive summands, and use B_h uniqueness and the disjointness of the signs. Recover the original positive-versus-appended slots with only a constant ordering factor. Thus there are at most C(H')^(k/h) original ordered records. At bounded H' one can use direct B_k signed uniqueness, since a nonempty B_h set is B_k by padding; if k=h no appended pool is needed. When H'>n^h use the trivial O(n^k) count for the same estimate.

Define T_(p,q,n) as n^(−k/2) times the sum of the characters defined by these ordered records in the younger octave. All their integer frequency coefficients before normalization are nonnegative and <=p!q! by the B_k argument. Hence Parseval restricted to any interval I in normalized frequency gives

    sum_(d/n^h in I) |T_hat(d)|² <= C (|I|+n^(−h))^(k/h).

The constant may be capped by the uniform total energy O_h(1).

## Wick normalization

For the ordinary complex Wick polynomial W_(p,q)(z), use the convention

    W_(p,q)(z)=sum_l (−1)^l binom(p,l)binom(q,l)l! z^(p−l) conjugate(z)^(q−l).

On the finite octave ||W_(p,q)(Z_n)−T_(p,q,n)||_2=O_h(n^(−1/2)). One direct proof uses the exact equality of all mixed scalar products of total combined degree <=2h having the same numbers of positive and negative slots with their values for independent unit-circle phases. For products among the terms of W and T the positive and negative total counts agree; B_h grants this exact independence comparison by padding when necessary. Thus it suffices to compare the corresponding polynomials in independent phases. In the expansion of Z_n^p conjugate(Z_n)^q, first pair off all indices occurring exactly once in each sign. Configurations left with only such pairs and the pairwise distinct uncontracted indices give

    sum_l binom(p,l)binom(q,l)l! T_(p−l,q−l,n) + O_h(n^(−1/2)) in L².

Indeed, for fixed uncontracted indices the number of assignments of the l canceled distinct indices is (n−k+2l)_l=n^l+O_h(n^(l−1)). For all other index coincidence patterns the normalized L² of their contribution is O_h(n^(−1/2)): with r distinct leftover nonzero phase indices and s distinct zero-net indices the squared norm is O_h(n^(r+2s−k)), since each nonzero exponent character fixes its indices up to permutation. Here r+2s<=k−1 if any nonzero index consumes at least two slots or any zero index consumes at least four. Triangular inversion gives the stated Hermite polynomial comparison. When testing a limit law one need not assume uniform integrability of products of total degree 2h: the multilinear count and this same finite L² error already bound the covariances on the finite approximants. For lower-order or truncated tests ordinary uniform integrability follows in the usual way when the available moment order is larger.

## Earlier observables

A polynomial of total degree <=h in Z_m and its conjugate has frequency support in [−C m^h,C m^h] and uniformly bounded L² norm. For arbitrary monomials its squared norm is an equal-sign moment of order at most h on each side. The restricted Parseval bound therefore gives covariance against T_(p,q,n) of size O((m/n)^(k/2)) by centering the older observable (at most doubling its norm). A nonempty all-distinct record with unequal sign counts could have zero integer sum, so no exact zero-mean assumption on the younger component is used. The estimate applies to the full scalar product even without centering.

For a fixed Lipschitz older test g one has ||(g(Z_m))'||₂<=Lip(g)||Z_m'||₂<=C_g m^h by the Sobolev chain rule and ordinary character orthogonality. Its L² norm after subtracting g(0) is uniformly bounded. Its Fourier L² norm above 2^j m^h is <=C_g 2^(−j). Divide the younger spectrum into the matching dyadic shells about zero. Their L² norms are <=C(2^j m^h/n^h)^(k/(2h)), also capped by a constant. Summing the products gives O((m/n)^(k/2)) because 1−k/(2h)>=1/2. The lattice correction is absorbed by m>=1. Returning to ordinary W on finite rows adds O_h,g(n^(−1/2)). For a pure all-positive or all-negative younger octave T there is even exact zero against a band-limited older polynomial once n/m exceeds a fixed constant: B_h counting gives a_n>=c_h n^h asymptotically and every younger pure signed frequency has magnitude >=a_n. This last separation uses octaves rather than full prefixes.

The spectral assertion concerns arithmetic Fourier coefficients and their rescaled measures or finite-approximant scalar products. Equality of a critical-product moment with a weak-law moment would require its own uniform integrability; no such additional claim is needed for the interval estimate.


## Endpoint correlations of ordinary weak laws

There is still a summability assertion on ordinary joint weak laws at the critical endpoint. Fix p+q=k≤h and take disjoint rank octaves [2^j n,2^(j+1)n) over any fixed finite interval of j, before passing n→∞ to a joint weak law. Their exact multilinear polynomials T_j have pairwise orthogonal integer frequency supports. Equality of signed outputs of two disjoint records with the same numbers of positive and negative sites would give a k-sum equality by cross-addition; B_k forces the same signed multisets (each record has disjoint positive and negative supports), impossible across disjoint octaves. Their squared norms are ≤p!q!, since each output has at most p!q! ordered records and there are at most (2^j n)^k records in total. For any fixed linear combination, use the L² approximation by the Wick polynomials proved above and then lower semicontinuity under joint weak convergence. On the ordinary weak-law probability space this gives

    ||Σ_j z_j W_(p,q)(Z_j)||₂² ≤ p!q! Σ_j |z_j|².

Hence for every fixed Y in L² of that law, Σ_j |E[conjugate(Y) W_(p,q)(Z_j)]|² ≤ p!q! ||Y||₂². This statement needs no endpoint uniform integrability and no cubic cap. In a stationary dyadic-index law (for example after logarithmic stationarization) the spectral measure of this sequence is absolutely continuous relative to Haar probability on the index circle, with density bounded by p!q!: apply the inequality to any trigonometric polynomial and use density. Thus its autocovariance at critical degree is square summable and tends to zero, without asserting the pointwise exponential bound on those untruncated critical weak-law covariances. If centering is necessary, projection away from constants preserves the same Bessel bound.
