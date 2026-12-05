# A pair-sum endpoint bound and a uniform obstruction to step densities

Uniformly over changing finite nonnegative integer B₃ rows,

    limsup |(A+A)∩[0,N]|/N^(2/3) < 0.821490.

This holds at individual endpoints. The moving logarithmic counting means satisfy the smaller bound 0.408921 from [LogarithmicPairTripleDensity.md](LogarithmicPairTripleDensity.md). The proof below also gives a quantitative obstruction to piecewise constant pair- and triple-sum densities, even for arbitrary vertex probability measures without an additive hypothesis.

## Convolution powers on a uniform grid

Let X have any probability distribution on [0,1]. For k=2 or 3 suppose the sum of k independent copies has probability density g in L²[0,k]. Let H_m be the histogram equal to the average of g on each interval of length 1/m, for an arbitrary positive integer m. Then

    ‖g−H_m‖₂ > (1/50) m^(−k/(k−1)).                                  (1)

More generally for any integer k≥2 put e=‖g−H_m‖₂. At frequency ξ=2πm one has

    1/(2πm) ≤ (k/2)(√(k/2) e)^((k−1)/k) + (k^(3/2)/√12)e.          (2)

For the centered transform of X write φ(t)=E exp(−it(X−1/2)), so |φ'|≤1/2. The centered transform of g is φᵏ. Each constant histogram cell has zero Fourier coefficient at ξ. The derivative of the centered transform of H_m at ξ has absolute value exactly 1/ξ, independently of the cell masses: integrating the linear prefactor times the exponential over any one cell gives its mass times the same complex number of absolute value 1/ξ, because all left endpoints have integral phase. The centering term itself vanishes at this frequency.

Since cosine and sine at ξ are orthogonal in L²[0,k], with equal squared norms k/2, the residual satisfies |φ(ξ)|ᵏ≤√(k/2)e by Bessel's inequality. The derivative residual has absolute value at most ‖x−k/2‖₂ e=k^(3/2)e/√12. Applying the derivative rule to φᵏ proves (2). For k=2, substituting e=1/(50m²) in the right hand side gives at most (1/√50+√(2/3)/50)/m<1/(2πm). For k=3 the corresponding substitution gives at most [(3/2)(√(3/2)/50)^(2/3)+3/100]/m<1/(2πm). Monotonicity gives (1).

## Counting true pair sums

Let m₀ be the mass of the unnormalized limiting vertex measure at height N, as in [EndpointTripleMomentBound.md](EndpointTripleMomentBound.md). When m₀>0 take X to have the normalized vertex law on [0,1]. For z=m₀³ the probability density g of X+Y has squared L² norm at most 2/z. Put p=P(X+Y≤1). Its two-cell histogram on [0,2] has levels p and 1−p. Orthogonality and (1) give

    p²+(1−p)²+1/2500 < 2/z.

The limiting normalized number of distinct pair sums up to N is m₀²p/2, because diagonal pairs vanish after quadratic normalization. Set a=1+2/2500=1251/1250. Maximizing the resulting upper bound amounts to maximizing

    4^(−1/3) (1+y)/(a+y²)^(2/3),   y=√(4/z−a) ≥ 0.

The derivative changes sign at y=√(4+3a)−2. The exact upper bound is therefore 0.8214894732208643… . The zero-mass tangent gives a zero normalized pair count. Applying the uniform smoothing argument in [FiniteEndpointTripleSmoothing.md](FiniteEndpointTripleSmoothing.md) gives a fully finite version for n=|A∩[0,N]| and all integer widths h≥1:

    |2A∩[0,N]| ≤ 0.821490 ((N+2h)(1+E(n,h)))^(2/3) + n/2.

Indeed normalize jittered vertices by N+2h so each original pair under the cutoff remains under the normalized cutoff. The same pair norm is bounded by 2/z with z=n³/[(N+2h)(1+E(n,h))]. At most n diagonal pairs require correction. Taking h=ceil(n^(1/3)N^(2/3)) gives the unrestricted uniform relative error O(N^(−2/9)).

## Finite-interval shape information

For any sequence of n-point B₃ sets A⊂[0,N] with n→∞ and N=O(n³), the distributions of the actual pair labels scaled by N and of the actual triple labels scaled by N have subsequential weak limits supported on [0,2] and [0,3]. Counting each label once or each ordered tuple once gives the same normalized limiting probability law, since repeated indices have relative frequency O(1/n). After taking a vertex limit, these laws are exactly its second and third convolution powers. The pair limit has an L² density by the primitive degree bound; the triple limit has a bounded density by exact B₃ uniqueness. Thus (1) excludes a histogram density by the displayed positive amount in every such individual limiting shape, on every fixed uniform physical mesh. No stationarity or density assumption on an infinite row is used.

## Direct finite distribution test

The Fourier derivative proof also works for singular vertex measures and finite atomic sums, without smoothing and without a cubic cap. Write ν for the sum law of k independent copies of X, k∈{2,3}, and let H be **any** probability histogram constant within each grid cell of length 1/m on [0,k]. Write W for the least expected |s−t| over couplings of ν and H. Then

    W > 1/[400 m^((2k−1)/(k−1))].                                    (3)

Indeed centered exponentials at ξ=2πm have Lipschitz constant ξ, and their derivatives as functions of the spatial variable have Lipschitz constant at most 1+kξ/2. The zero Fourier value and fixed derivative of H therefore give

    1/(2πm) ≤ (k/2)(2πmW)^((k−1)/k) + (1+kπm)W.

If W is at most the claimed threshold, multiplication by m bounds the right side by (k/2)(7/400)^((k−1)/k)+(1+7k/2)/400, which is smaller than 7/44 for both k=2 and k=3. This contradicts π<22/7.

In particular, take any n-element B₃ row, rescale its vertices affinely into [0,1], and let F_k(t) be the fraction of its actual distinct k-sum labels at most t in that scale. Every piecewise linear cumulative distribution G on this uniform grid satisfies

    sup_(0≤t≤k)|F_k(t)−G(t)|
       ≥ 1/[400 k m^((2k−1)/(k−1))] − k(k−1)/n.                      (4)

For the ordered independent-sample sum the bound without the subtraction follows from the interval formula W=∫|F−G|≤k sup|F−G|. The empirical actual-label law assigns equal mass to the unordered multisets of rank k, by B₃. Conditioned on pairwise distinct vertices, that law and independent sampling agree. The former probability of repetitions equals 1−∏_(j=0)^(k−1)(n−j)/(n+j)≤k(k−1)/n for n≥k, and the latter is at most k(k−1)/(2n). Their total variation distance is at most the larger repetition probability, by coupling inside the common distinct part. For n<k the stated bound is automatic. Formula (4) applies in particular to linear interpolation of the empirical grid values themselves. It gives a finite, location-independent departure from uniform interpolation for both pair and triple labels, even as the number of cells grows with n.
