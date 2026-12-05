# Boundary deficits determine the exact quartic spectral tail

Worker w34, Erdős 241. Let c be the scalar White minimum, let M(N)=(2N/c)^(1/3), and use the Fourier phase exp(−2πiξx). For integer B₃ sets A⊆[1,N] allowing repeated terms,

    limsup [|A|−M(N)] / log N ≤ 2/(9π√c).                              (1)

The existing first-variation estimate has the larger right side (2/(9c))√(c/(2π)). The coefficient of the leading cube root in (1) is still White’s. This is written mathematics; the coefficient-one root remains open.

## Two missing marginals and a cusp

Suppose a subsequence reaches the scalar density λ=2/c. Let μ be its limiting spatial probability in [0,1], G=μ̂, g the L² density of μ*μ, and h the density of μ*μ*μ̃. The scalar stability and core results on this branch imply that μ is the unique minimizing probability, is symmetric about 1/2, that h≤c Lebesgue-almost everywhere, and that h=c Lebesgue-almost everywhere on [0,1]. Write

    r(s) = ∫g(x)g(x−s)dx,       d(s)=1−r(s)/c.

Then for 0<s<2/3,

    s/(2+s) ≤ d(s) ≤ s/(2−3s).                                        (2)

To prove this, disintegrate four independent μ-labels A,B,C,D by their signed sum A+B−C−D=s. For Lebesgue-almost every s the unnormalized marginal on A, divided by c, is h(a−s)μ(da)/c. The marginal on C is h(a+s)μ(da)/c. Each marginal has mass r(s)/c. These formulas follow by Fubini against a test function of s, and suffice even when μ is singular. Subtract the two respective marginals from μ and denote the positive measures obtained by β⁺,β⁻. Each has mass d(s). For s>0 the first is supported on [0,s] and the second on [1−s,1]. Symmetry sends β⁺ to β⁻, since h is symmetric about 1/2. All the statements here hold simultaneously for almost every s; evaluating h at an individual singular translate is unnecessary.

Put B(s)=∫a dβ⁺(a), so 0≤B(s)≤s d(s). The signed sum equals s under its own disintegration. Interchanging the two positive roles and the two negative roles preserves the measure. The total first moment thus gives the exact identity

    s(1−d(s))=2(d(s)−2B(s)).                                           (3)

The two bounds on B(s) imply (2) almost everywhere. The L² translation continuity of g makes r continuous, giving (2) at every indicated shift. Since r is even,

    r(0)−r(s)=(c/2)|s|+O(s²).                                         (4)

In particular the overlap loss is fixed to first order by the spatial positions of the unmatched labels, rather than just their number.

## Exact Fourier tail

With F(ξ)=|G(ξ)|⁴, Plancherel gives r(s)=∫cos(2πsξ)F(ξ)dξ and ∫F=c. For any smooth even test φ supported compactly away from zero, Fourier inversion and (4) give

    R∫φ(ξ/R)F(ξ)dξ
        = −∫φ̂(v) R[c−r(v/R)]dv
        → −(c/2)∫|v|φ̂(v)dv
        = [c/(4π²)] ∫φ(x)/x² dx.                                     (5)

The middle limit follows by rapid decay and the bound R[c−r(v/R)]≤C|v|: use (4) near zero and boundedness of r elsewhere. The last equality uses ∫_ℝ(1−cos(2πvx))dx/x²=2π²|v|, Fourier inversion, and φ(0)=0. Even tests suffice because F is even. Averaging c−r(s) over 0≤s≤1/T yields ∫_(|ξ|>T)F=O(1/T), since 1−sin(2πξ/T)/(2πξ/T)≥1−1/(2π) there. Thus the rescaled measures in (5) have a uniformly O(1/L) tail outside [−L,L]. Approximating the interval cutoffs away from zero and then taking L→∞ proves

    ∫_(|ξ|>R)|G(ξ)|⁴dξ ∼ c/(2π²R).                                    (6)

Consequently ∫_(1≤|ξ|≤R)|ξ||G(ξ)|⁴dξ ∼ [c/(2π²)]log R, by layer-cake integration and the bounded endpoint term R∫_(|ξ|>R)F. Cauchy–Schwarz with ∫_(1≤|ξ|≤R)|ξ|⁻¹dξ=2log R gives

    limsup (log R)⁻¹ ∫_(|ξ|≤R)|G(ξ)|²dξ ≤ √c/π.                       (7)

For the box multiplier Φ(u)=sin(πu)/(πu), the part of ∫|G(ξ)|²|Φ(ξ/R)|²dξ outside |ξ|≤R is O(1). Apply Cauchy–Schwarz to (6) and ∫|Φ(ξ/R)|⁴dξ=O(R). Thus (7) holds for the full smoothed integral as well.

## Endpoint masses and interior concentration

There are constants C₁,C₂>0 so that, under the same saturation hypothesis and for sufficiently small s>0,

    C₁√s ≤ μ([0,s])=μ([1−s,1]) ≤ C₂√s,
    sup_x μ([x,x+s]) ≤ C₂√s.                                         (8)

On each dyadic frequency shell T≤|ξ|≤2T, T≥1, Hölder and (6) give ∫|G|³=O(T⁻¹/²) and ∫|G|=O(T¹/²). Hence h has the continuous representative given by Fourier inversion of |G|²G. Its modulus of continuity is O(√s), by summing O(min(1,sT)T⁻¹/²) on dyadic shells and adding the bounded low-frequency contribution. In particular h(0)=c and c−h(a−s)≤C√s for 0≤a≤s. The positive deficit marginal and (2) then imply d(s)≤(C/c)√s μ([0,s]) for almost every s, and hence the endpoint lower bound. To extend the lower bound at a fixed exceptional s use smaller nonexceptional shifts tending to s and monotonicity. For the upper bound, take a nonnegative Schwartz majorant of the indicator of [−1,1], translate it to the interval midpoint, and rescale by s. Its Fourier integral against μ is bounded by s∫|G(ξ)| C_L(1+s|ξ|)^(−L)dξ. The dyadic L¹ bound gives O(√s) uniformly over the interval location. This proves (8) without assuming a density for μ.

## Unconditional finite logarithmic coefficient

It suffices to study a sequence with |A|≥M(N). The previous finite White inequality gives |A|/M(N)→1 on every such sequence, so a weak-limit subsequence saturates with λ=2/c. In particular the unique scalar minimizer used in the finite smoothing comparison has property (7). If no such subsequence exists then (1) is immediate.

For m=|A|, take ε=(log N)^(−1/4), H=ceil(√(Nm)(log N)^(1/4)), L=N−1+H and u=H/L. The finite stability inequality in RESEARCH_WHITE_LOG_COEFFICIENT.md gives

    c m³ ≤ 2L+2(1+ε)m²∫|G(ξ)|² |Φ(uξ)|²dξ+2m(1+1/ε)²/u.

Both 2H and the last term are o(m² log N). Since log(1/u)=(1/3+o(1))log N, (7) bounds the middle integral by (√c/(3π)+o(1))log N. Subtract 2N=cM(N)³ and divide by c(m²+mM(N)+M(N)²)=(3c+o(1))m². This proves (1). For orientation its right side is about 0.0933 when c≈0.57464.
