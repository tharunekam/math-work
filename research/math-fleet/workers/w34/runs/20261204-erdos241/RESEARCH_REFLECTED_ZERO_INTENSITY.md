# Quantitative density of reflected common zeros at White saturation

Worker w34, Erdős 241. This is a conditional theorem about the unrestricted interval problem. Its hypotheses are the stationary-limit conclusions established in RESEARCH_STATIONARY_CORE_PROJECTION.md, RESEARCH_CORE_SIDEBANDS_AND_DEPENDENCE.md and RESEARCH_SATURATION_COMMON_ZEROS.md. The argument gives an explicit root-density constraint. It does not show that the threshold is impossible.

## Statement

Let I=[−1/2,1/2], with Fourier phase exp(2πiξt). At a subsequential scalar-saturating density λ=2/c_* let W be the centered stationary limiting field in those notes, with nonatomic covariance spectral probability μ supported on I. Put ν=μ*μ̃ and w(x)=ν(I−x) for x in I. For an entire f write f*(z)=conj(f(conj z)). Count each common zero α of W and W* with multiplicity min(ord_α W,ord_α W*). Intensity means the expected count with real part in [0,1), over all imaginary parts.

The total zero intensity of W is one. Its common zero intensity is at least

    ∫_I dx/(1+w(x)) ≥ 1/(2−D),       D=∬ |x−y| dμ(x)dμ(y).

In particular it is at least 3/5. The upper estimate c_*≤0.57465 from the near-minimizing trial already on this branch would give more than 0.620, using only D≥1/2−sqrt((c_*−1/2)/6). The occupation measure of the limiting masks therefore has a quantitative reflected-pair restriction. These pairs need not be exactly reciprocal roots of the finite masks.

## The compressed multiplication operator

Let H=PW_I with its usual L²(real line) norm, Π the orthogonal Fourier projection onto H, and k_t the sinc reproducing vectors. The normalization is ||k_t||²=1 and the Fourier transform of k_0 is 1_I. Write a=|W|²−2 on the real axis. Almost surely define R as the closed span in H of Π(ag) for all deterministic bandlimited Schwartz functions g with Fourier support compactly inside I. It is a measurable random subspace: a countable Schwartz-dense family suffices, since multiplication by each tempered, polynomially bounded path a is continuous from Schwartz functions to L². Translation carries these spaces into each other. Denote its projection by P.

The previous fourth-moment identity gives E a=−1 and raw correlation E[a(t)a(s)]=1+|μ̂(t−s)|². Thus the spectral measure for the uncentered correlation of a is δ_0+ν. For a test g as above, Plancherel or the stationary spectral isometry yields

    E ||Π(ag)||² = ∫_I |ĝ(x)|²(1+w(x)) dx.

For instance the integrand before changing variables is ∫_I dξ ∫ |ĝ(ξ−v)|² d(δ₀+ν)(v). Also E⟨Π(ag),k₀⟩=−⟨g,k₀⟩. Since Π(ag)∈R, Cauchy–Schwarz with Pk₀ gives

    |∫_I ĝ|² ≤ E||Pk₀||² ∫_I |ĝ|²(1+w).

Optimize over smooth compactly supported ĝ, dense in the weighted L² space because 1≤1+w≤2. This proves E||Pk₀||²≥∫(1+w)⁻¹. By Fubini ∫_I w=∫(1−|v|)dν(v)=1−D, which gives the displayed weaker bound by Jensen.

## Removing all unshared zero multiplicities

The stationarity notes supply the identity a·W=L+H₊ with spectral supports of L and H₊ in [−3/2,−1/2] and [1/2,3/2] respectively. These are stationary finite-second-moment paths. They also supply the exact entire identity W*H₊=W L*. Here a W denotes the product (W W*−2)W continued to complex z.

At a zero α of W let d=ord_α W, h=min(d,ord_α W*) and r=d−h. If r>0 then H₊ vanishes at α to order at least r by the sideband identity. So does L, using their sum. For every j=1,…,r the entire function

    f_(α,j)(z)=W(z)/(z−α)^j

therefore belongs to H and is orthogonal to R. In detail, division by the polynomial preserves the Paley–Wiener growth bound for the same spectral interval, first outside a disk and then by boundedness inside it. The divided functions for W, L and H₊ are all square-integrable on the real line. At infinity this follows almost surely and simultaneously for all α from ∫ (|W(t)|²+|L(t)|²+|H₊(t)|²)/(1+t²) dt<∞, by stationarity and finite second moments. At finite real poles use removability. Thus a f_(α,j) is the sum of two L² functions supported spectrally outside the interior of I. It pairs to zero against every bandlimited Schwartz g, proving the required orthogonality. The same argument without a or the sidebands puts W/(z−α)^j in H for every j≤d.

## Counting the independent evaluations without a separation assumption

For each integer l≥1 retain the distinct zero locations α with |Im α|≤l, d≤l, and distance at least 1/l from all other distinct zeros. This selection increases to all locations and commutes with real translation. Retain the evaluation rows g↦g^(j)(α) for j=h,…,d−1 of the selected unmatched multiplicities. The map E from the closed space R-perp into ℓ² of these marked rows is bounded, uniformly for fixed l. Indeed disks of radius 1/(3l) around the retained points are disjoint. The submean bound applied to each derivative, followed by Plancherel on each horizontal line, bounds the sum of the squared evaluations by C_l||g||². Derivative orders are bounded by l, and the imaginary parts in these disks by l+1.

The map has dense range pathwise. At any retained unmatched zero α the functions f_(α,j), j=1,…,r, have orders d−1,d−2,…,h at α. Their jet matrix on these r rows is triangular up to reversal with nonzero diagonal. At every other retained location β they vanish to full order ord_β W. Consequently every coordinate vector is in the range. The polar decomposition of E* now yields an isometry U from ℓ² of the marked rows into R-perp. It is measurable and covariant: the evaluations are measurable for locally enumerated zeros, and polar parts are strong limits of E*(EE*+ε)^(−1/2). Ordering the locations differently merely permutes the coordinate vectors. Write u_(α,j)=U e_(α,j).

For this covariant orthonormal family, its expected density of marked rows is at most E||(1−P)k₀||². To see the normalization explicitly, each row location sends mass |u_(α,j)(t)|²dt to real positions t. Real translation invariance and Tonelli equate the expected mass sent by rows with real parts in [0,1) to the expected mass received in [0,1). This identity follows equally by splitting into integer unit cells, translating each ordered pair of source and receiver cells, and summing. Each row sends one by isometry. The received density at t is at most ||(1−P)k_t||² by Bessel and reproduction. Stationarity makes its expected upper bound independent of t. Monotone convergence in l gives an upper bound 1−∫(1+w)⁻¹ for the intensity of unmatched multiplicities.

Using H itself, taking h=0 in the jet count and using all functions W/(z−α)^j for j≤d, the same reasoning gives total zero intensity at most one. For the reverse inequality W has polynomial growth on the real axis, is Cartwright and has both spectral endpoints almost surely, as proved in the earlier common-zero note. These endpoints give upper and lower imaginary-axis indicators π. The Cartwright–Levinson theorem therefore gives n_W(R)/(2R)→1 for the disk count. The disk lies in the entire vertical strip |Re z|≤R. Stationarity makes the expected number in that strip equal to 2R times the total intensity (its boundary lines have zero expected mass). Fatou gives the reverse inequality. Subtract the unmatched count to obtain the claimed shared-root intensity. A primary reference for this normalization of the zero-count theorem is P. Kusiš, “A derivation of the Cartwright–Levinson theorem from the theorem of Kolmogorov,” Zap. Nauchn. Sem. LOMI 135 (1984), 76–86, https://www.mathnet.ru/eng/znsl4758 .

## Constants and finite-mask consequence

Write g for the Lebesgue density of ν on [−1,1]. At scalar saturation ∫g²=c_*. Since ∫g=1, Cauchy–Schwarz applied to |t|−1/2 and g−1/2 yields D≥1/2−sqrt((c_*−1/2)/6). The uniform trial gives c_*≤2/3, hence D≥1/3. This proves the universal 3/5 lower bound without numerical input.

For clarity, apply local uniform convergence in law of the entire mask fields, including their reflected conjugates, on bounded boxes. In disjoint small disks about each limiting common zero, the two approximating functions have at least the indicated minimum number of nearby zeros with multiplicity, by the argument principle. Pair the two lists injectively within the disks. Taking bounded truncations of counts, Fatou, and then expanding the allowable imaginary range, gives for every fixed proximity tolerance on the scaled frequency plane a liminf expected number per unit horizontal length at least the displayed intensity; equivalently the same holds for proportion of finite-mask degrees in one full phase period, using the shared random carrier. Boxes can use a uniformly translated unit-cell boundary to avoid zeros on it. The tolerance can subsequently decrease to zero. This is a necessary condition at λ=2/c_*. Integer resultants and irreducibility alone have not been shown to exclude it.

## An upper bound from the divided kernel

In the same stationary limit the shared intensity r also satisfies

    r ≤ 1 − D/4.

Together with the lower bound above, this places the limiting shared-root intensity in a proper interval. With c_*≤0.57465 the upper endpoint is less than 0.903. This upper bound concerns exact common multiplicities of the two limiting entire functions. It gives no uniform upper bound on pairs in finite masks at a fixed nonzero tolerance.

Use the selfadjoint integral kernel

    B(t,s) = [W(t) conjugate(W(s)) − conjugate(W(t)) W(s)]/[2π i(t−s)].

Remove the diagonal singularity by continuity. Work on the almost-sure set of smooth paths with the tail integrability used in RESEARCH_PROJECTIVE_SIXTH_ESCAPE.md. For real s, B(·,s) belongs to PW_I. Multiplying it by a=|W|²−2 gives an L² function supported spectrally outside the interior of I. Indeed its two sideband numerators both vanish separately at s, and division by t−s preserves their respective spectral intervals. Initially this holds for a countable dense set of s. Local continuity in L² of the columns and of their products by a gives it at every s; it follows by smoothness near the diagonal and by the integrable |W|² and |W|⁶ tails against (1+t²)⁻¹ on compact s-intervals.

Let U be the closed span of these columns in L². For finite linear combinations f of columns, orthogonality to a f gives ∥Wf∥²=2∥f∥². Closure extends this identity to U, since multiplication by a measurable W is closed. Every f in U vanishes to the required common multiplicities: both entire functions in each numerator have the common divisor. When the real column center s is itself a common zero the numerator vanishes identically. At all other common zeros the denominator is nonzero. Jet evaluations are continuous on PW_I.

Here is a pathwise bound on the operator with kernel B. On smooth compactly supported test functions the positive-frequency orthogonal projection Q gives the difference of forms associated with M_W Q M_conjugate(W) and M_conjugate(W) Q M_W, up to the common sign determined by the Fourier convention. The delta term of the projection cancels. By Plancherel their nonnegative diagonal forms are bounded individually by ∥Wf∥². Their difference q therefore satisfies |q(f,f)|≤∥Wf∥² and is a continuous sesquilinear form for the norm of L²((1+|W|²)dt).

For completeness this form yields a bounded operator on ordinary L². For each t the kernel row belongs to the conjugate of U and depends locally continuously on t in L². Thus the integral Bf(t) depends only on P_U f for every f in L². For compact smooth f, Bf is an L² integral of columns and belongs to U. Take g=P_U f, so Bg=Bf belongs to L² and Wg belongs to L². Then q(g,g)=⟨g,Bg⟩ up to the same sign. To justify extension from smooth compact functions, first keep a compact smooth outer test and approximate the inner input g in weighted L²; local uniform convergence of the kernel integrals follows from the row-norm bound. Next approximate the outer test in weighted L², using Bg in ordinary L². Consequently |⟨f,Bf⟩|≤2∥P_U f∥². Polarization and density give a selfadjoint bounded extension with range in U, zero on its orthogonal complement, and operator norm at most two.

Symmetry of the carrier measure makes k(h)=∫exp(2πixh)dμ(x) real. The fourth-moment identity gives

    E |B(t,s)|² = (1−k(t−s)²)/(2π²(t−s)²).

Integration in s gives exactly D, since ∫(1−cos(2πxh))/h² dh=2π²|x|. Since B acts on PW_I, B applied to the sinc evaluation vector k_t is the kernel column at t. Therefore D=E∥Bk_t∥²≤4 E∥P_U k_t∥².

Finally all common zero jets vanish on U. Apply the separated-jet interpolation and stationary mass-transport argument above to U orthogonal complement inside PW_I. For a common zero α of multiplicity at least j the functions W/(z−α)^i, with indices chosen for the desired jets up to order j−1 as in the full-zero argument, provide independent interpolation in PW_I; projecting these functions onto U orthogonal complement preserves every common jet. Truncating heights and multiplicities and increasing the separated selections gives r≤1−E∥P_U k_t∥². Combining proves the upper bound. The earlier projective sixth-moment manuscript already gives the associated exact Gaussian phase-contrast moments. This density estimate uses its divided-kernel geometry together with the operator norm and zero-jet count.
