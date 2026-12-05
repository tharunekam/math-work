# A finite lower bound for the mean pairwise distance of an integer B3 set

Worker w34, Erdős 241. The signed triple multiplicity of a B3 set gives a spatial spacing inequality on the original integer labels. This is a written theorem; no priority claim or solution of the coefficient-one interval problem is asserted. The triangular density test that starts the proof arose from the independent two-label analysis.

For nonempty finite integer B3 sets A of size m write G(A)=m⁻² Σ_(a,b∈A) |a−b|, with ordered pairs. Put κ=1+1/8100000. For every positive integer H,

    G(A) > (κ m³/9)/(1+3m(m−1)/(4H)) − H/3.                          (1)

Using the local B3 bound on the smoothing error improves the consequence to G(A) ≥ κ m³/9 − O(m^(12/5)), as shown below. For an interval sequence with N→∞, m³/N→λ>0 and limiting empirical spatial law μ on [0,1], its Gini mean difference M=E|X−X'| satisfies M≥κλ/9. The limiting probability argument below in fact gives strict inequality. The result uses neither extremality nor a conjectural bound on Λ.

## Probability inequality

For any probability μ on the line with finite first moment and with bounded signed triple density h=d(μ*μ*μ̃)/dx,

    E|X−X'| · ||h||∞ > (2/9)(1+1/8100000).                            (2)

Here X,X' are independent with law μ. A point mass cannot have such an h. Dilate labels by the reciprocal of their positive Gini mean difference, so E|X−X'|=1. Let C=||h||∞ in these units. The law of D=X−X' has an L² density g with I=∫g²≤C. Indeed integrating h against μ convolved with a positive Gaussian approximate identity of integral one bounds its integral by C. The same integral on the Fourier side is ∫ |μ̂(ξ)|⁴ exp(−εξ²) dξ, with the corresponding Gaussian normalization. Monotone convergence and Plancherel prove the assertion, also for singular μ. In particular h=μ*g almost everywhere.

Let T(x)=(1−|x|/3)_+/3. Then ∫T²=2/9 and ∫gT≥1/3−E|D|/9=2/9. More precisely,

    ||g−T||²₂ + (2/9) E(|D|−3)_+ = I−2/9 ≤ C−2/9 = δ.               (3)

To separate C from 2/9 uniformly, we will compare the signed density with μ*T near a median. We may assume C≤1/4, since larger C already implies (2). Every interval J of length L satisfies μ(J)³≤3CL: three labels in J have their signed triple in an interval of length 3L. This makes μ atomless and implies the quantile separation Q(v)−Q(u)≥(v−u)³/(3C).

Let c be a median, and F the continuous distribution function. The usual CDF integrals for E|D| and E|X−c| give

    1−E|X−c| = ∫ min(F(x),1−F(x)) |1−2F(x)| dx ≥ 1/(240 C) ≥ 1/60.  (4)

For the bound, the function p(1−2p) on [0,1/2] exceeds y, 0<y<1/8, between roots (1±sqrt(1−8y))/4. The portion of the real line where F is strictly between these levels has length at least their difference cubed divided by 3C, using inner quantiles and passage to the endpoints. The reflected levels in [1/2,1] give another disjoint interval with the same lower bound. Layer-cake integration gives 2/(3C) times ∫_0^(1/8) (sqrt(1−8y)/2)³ dy = 1/(240C).

Let U now be uniform on the interval of radius b=1/90 centered at c, independent of X. Since T(z)≥1/3−|z|/9, (4) and E|U−c|=1/180 give

    E T(U−X) ≥ 1/3−(1−1/60+1/180)/9 = 2/9+1/810.

Young's inequality and (3) give ||μ*(g−T)||₂≤√δ. The probability density of U has L² norm √45. As E h(U)≤C, Cauchy–Schwarz gives

    δ + sqrt(45δ) ≥ 1/810.

If δ≤1/36450000, then sqrt(45δ)≤1/900, forcing δ≥1/8100, a contradiction. Hence C>2/9+1/36450000=(2/9)κ. Rescaling proves (2). No characterization of Fourier phase or existence of an optimizer is needed.

## Recovering a finite statement for integer sets

Take X=a+V with a uniform on A and V independent and uniform on [0,H]. Its signed triple has a density obtained by convolving the ordered signed triple counts on integers with the density b_H of V₁+V₂−V₃, and dividing by m³. We have sum_(k∈Z) b_H(x−k)=1 almost everywhere since one independent uniform jitter on an interval of positive integer length is uniform modulo one. The maximum of b_H is 3/(4H), by convolving the symmetric triangular pair density with the final uniform interval, or integrating the triangle over its centered interval of length H.

For B3 the ordered signed triple count on k equals 2·1_(A+A−A)(k)−1_({2a−b:a,b∈A})(k)+(2m−2)·1_A(k). Consequently

    ||h_X||∞ ≤ [2+3m(m−1)/(2H)]/m³.

The triangle inequality gives E|X−X'|≤G(A)+E|V−V'|=G(A)+H/3. Substitution in the strict probability inequality gives (1). There is a sharper finite version of (1) with the factor m(m−1) in its denominator replaced by (m−1) min(m,1+(18H)^(1/3)). Indeed b_H(x−a)>0 only for a in an open interval of length 3H. Its integer labels fit in a translated interval of 3H consecutive integers. For k B3 labels there, the elementary signed packing estimate k²(k−1)≤18H gives k≤1+(18H)^(1/3). Only those labels contribute to the exceptional sum. With H=ceil(m^(12/5)) the error in replacing the new denominator by one costs O(m⁴H^(−2/3)) and the Gini jitter costs H/3, both O(m^(12/5)). As another consequence, the standard deviation of the uniform law on A is at least sqrt(3)G(A)/2 by Cauchy–Schwarz in the quantile formula G(A)=2∫(2p−1)(Q(p)−E X)dp. In a positive-density interval limit with N→∞, the signed triple law is bounded by 2/λ by the weak signed counting bound; applying (2) directly retains strictness there. Combined with the positive-definite shifted four-term kernel from RESEARCH_EXTREMAL_PROFILE_SIX_TERM_COUNTS.md, this gives both limiting six-term coefficients at most 2−2κλ/27 (nonzero shifts for the balanced count).
