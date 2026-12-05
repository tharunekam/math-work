# An explicit density bound for distinct triple sums

For every sequence of integer B₃ sets A_N⊂[0,∞), including finite sets that change with N,

    limsup |(A_N+A_N+A_N)∩[0,N]|/N
        ≤ (7/12) Γ(4/3)³ − 1/2620 < 0.414995.                         (1)

This improves the explicit deficit 1/110000 in [SmoothTripleDensityDeficit.md](SmoothTripleDensityDeficit.md). The argument uses the same classical finite vertex estimate and the true signed-triple uniqueness for B₃ sets. The quantitative changes are one-sided transport against a pair measure, a convexity bound for the tent integral, and a second term in the comparison of triple convolutions. The proof applies to represented labels without multiplicity.

## Limit normalization and pair density

Pass along a subsequence attaining the limsup. As in [ExtremalTripleSumDensity.md](ExtremalTripleSumDensity.md), normalize the scaled vertex measure by (7/2)^(1/3), using Green's bound on the maximum size of B₃ subsets of intervals. On [0,1] the limit ν has mass at most one. With λ([0,t])=t^(1/3),

    D(t)=λ([0,t])−ν([0,t])≥0,       U=∫₀¹D(t)dt.

The ordered signed-triple convolution ν*ν*ν̃ has density bounded by 4/7, where ν̃ is ν reflected in zero. Indeed each noncancelled signed sum has at most two ordered representations, and the repeated or cancelling diagonals disappear under cubic normalization. The pair convolution γ=ν*ν therefore has a density g with ||g||₂≤sqrt(4/7). To see this, γ*γ̃=(ν*ν*ν̃)*ν̃ has density at most 4/7. For every smooth probability mollifier η, the square L² norm of γ*η is the value at zero of γ*γ̃*η*η̃ and is at most 4/7. Weak compactness gives the claim. See also [FinitePairClockTransport.md](FinitePairClockTransport.md) for the discrete interval estimates.

Write T=(λ*λ*λ−ν*ν*ν)([0,1]). The limiting distinct-label count is at most (7/12)(Γ(4/3)³−T), by convergence of the normalized vertex convolutions and six permutations away from repeated entries. In particular (1) follows if (7/12)T≥1/2620.

## One-sided tent transport

Let s=1/22, a=10/11. Let k be the tent supported on [0,2s] with maximum one at s, and ψ the cutoff equal to one on [0,a] and linear from one to zero on [a,1]. Use φ(x,y,z)=ψ(z)k(z−x−y). The signed-triple density bound gives ∫φ dν³≤4s/7. Telescoping the replacement of x, then y, then z in ∫φ dλ³ gives

    ∫φ dλ³−∫φ dν³ ≤ K U,
    K=2s^(−1/3)+sqrt(4/7)[s^(−1/2)+11sqrt(2s/3)] < 10.61.            (2)

Here are the estimates in (2). For a Lipschitz function f with f(1)=0, ∫f d(λ−ν)=−∫D f′, and only the negative part of f′ contributes to an upper bound. In the x and y replacements z still has law λ. The negative derivative is supported where z∈[x+y,x+y+s] and has size at most 1/s. After integrating z, its mass is controlled by (u+s)^(1/3)−u^(1/3), where u is the other nonnegative coordinate. This positive function decreases with u. Its integral against ν is thus at most its integral against λ. Extending the latter integral to infinity gives

    ∫₀∞ [(u+s)^(1/3)−u^(1/3)] d(u^(1/3))
       = (s^(2/3)/6) B(1/3,1/3) ≤ s^(2/3).

Indeed integration in the increment s gives the beta integral, and B(1/3,1/3)=2∫₀¹ t^(−2/3)(1+t)^(−2/3)dt≤6. Each of these two replacement costs is at most s^(−1/3) U.

In the z replacement the law of x+y is g. The negative part of k′ is supported on an interval of length s and bounded by 1/s. The derivative of ψ costs 11 times k, whose L² norm is sqrt(2s/3). Cauchy–Schwarz gives the final cost in (2). At s=1/22, K=2 cubert(22)+sqrt(88/7)+sqrt(44/21).

## The tent against the homogeneous measure

Set J=Γ(4/3)²/Γ(5/3), so (λ*λ)′(u)=(2J/3)u^(−1/3) on 0<u<1. Restrict to z≤a where ψ=1. For 0<v≤2s put

    G(v)=∫₀^(a−v) u^(−1/3)(u+v)^(−2/3)du
        =∫₀^(1−v/a) w^(−1/3)/(1−w) dw.

Then ∫φ dλ³ ≥ (2J/9)∫₀^(2s) k(v)G(v)dv. On this interval G is convex, since G′(v)=−(1−v/a)^(−1/3)/v and G″(v) has the sign of 1−4v/(3a). The normalized tent k(v)/s has mean s. Jensen gives ∫φ dλ³ ≥ (2J/9)sG(s). Consequently

    U ≥ [(2J/9)G(s)−4/7]/(22K).                                       (3)

The area calculation in [TripleDensitySmooth.lean](finite-packing/TripleDensitySmooth.lean) gives J>22/25. With r³=1−s/a=19/20, the series G(s)=Σ_{j≥0} 3r²(19/20)^j/(3j+2) has positive terms. The bound r²>966/1000 and the first 128 terms rounded down to millionths give G(s)>3718080/1000000>743/200 (the strict inequality before 3718080 follows already from the positive omitted tail).

## Recovering the second convolution loss

Expanding T by replacing its three factors separately gives

    T ≥ ∫₀¹ D(x) [(λ*λ)′(1−x)+(λ*ν)′(1−x)] dx.                       (4)

The omitted term is ∫D(1−y)d(ν*ν)(y) on [0,1] and is nonnegative. The first term alone gives T≥(2J/3)U. Suppose (7/12)T≤1/2620, since the larger case is already done. Then U≤1/880.

We show that the square-bracketed weight in (4) exceeds 99/100 almost everywhere. Put y=1−x and t=y^(−1/3). If t≥17/10, the first summand alone is at least (44/75)(17/10)>99/100. Suppose 1≤t≤17/10. Fix τ=1/16. For a lower bound on (λ*ν)′(y), truncate the kernel (y−v)^(−2/3)/3 on v∈[0,y]. Leave it as given up to v=(1−τ)y and replace the terminal segment by the line from its value there to zero at y. Call the resulting function f_y, extended by zero above y. Its positive derivative on the first part helps the lower bound on ∫f_y dν. Its unique negative slope has absolute value 1/[3(τy)^(5/3)], so

    ∫f_y dν ≥ ∫f_y dλ − U/[3(τy)^(5/3)].

The truncation removed from ∫f_y dλ at most (1/3)(1−τ)^(−2/3) τ^(1/3) y^(−1/3), by bounding λ′(v) on the deleted segment. On adding the first summand (λ*λ)′(y), the weight is therefore at least

    [4J/3−τ^(1/3)/(3(1−τ)^(2/3))] t − [1/(3τ^(5/3))] U t⁵
       ≥ (103/100)t−(34/880)t⁵.

The latter polynomial is concave on [1,17/10] and exceeds 99/100 at both endpoints. This proves the claimed bound in (4). Finally, (3) implies

    (7/12)T ≥ (7/12)(99/100)U
      > (7/12)(99/100)[(2/9)(22/25)(743/200)−4/7]/[22(1061/100)]
      > 1/2620.

This concludes (1). The [integer certificate](finite-packing/TripleDensityTransport.lean) checks the positive series, the radical cutoffs after clearing powers, the two endpoints, and the final rational inequality. The measure-theoretic estimates are the paper argument above.

For the decimal comparison, use Γ(4/3)=∫₀∞exp(−u³)du. The even Taylor polynomial of exp(−v) through degree 120 is an upper bound on v≥0 by the integral remainder. Integrating on 0≤u≤3 gives terms (−1)^j 3^(3j+1)/[(3j+1)j!]. Rounding the positive terms up and the absolute values of negative terms down, each to the nearest trillionth in the indicated direction, gives at most 892979511629/10¹². The tail beyond 3 is at most exp(−27)/27≤1/(27·2²⁷), using the tangent line to u³. Hence Γ(4/3)<8929796/10⁷, which suffices for (1); the same integer certificate checks the last comparisons.
