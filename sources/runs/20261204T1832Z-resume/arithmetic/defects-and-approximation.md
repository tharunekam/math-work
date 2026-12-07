# Rational defects and a prime-gap improvement

Paper-level deductions, 4 December 2026. No Lean verification or full root proof is claimed.

## Sparseness and inverse-defect weight

Let x=a/b be nonattained in (0,1) with a and b positive coprime integers. Put k_m=bφ(m)−am and restrict to squarefree m. For m>1 write m=np with p its largest prime. Then k_m=p k_n−bφ(n). If k_n>0, this gives p²≤bm+|k_m|p. If k_n<0, it gives p≤|k_m|. Nonattainment excludes k_n=0. Thus, for t>1 fixed, X<m/|k_m|≤tX and 1≤|k_m|≤K(X)=X^{o(1)} imply P⁺(m)≤X^{1/2+o(1)}, uniformly on both sides.

Suppose F'(x)=d is finite. Fix either sign σ and select 1≤σk_m≤K in that normalized range. Then

    limsup (1/log X) ∑_m 1/|k_m| ≤ (30/43)e^γ x d log(t)/b.

For d=0 the previous signed-defect estimate suffices. For d>0 and fixed 30/43<α<1, all selected patterns omit the primes in (X^α,X]. Let E_X be this gap event on the Bernoulli prime space. For every compactly supported Lipschitz test f on the rescaled coordinate and T the final Euler product, the localized one-band Poisson factorial moments in the linked-prime-bands note give

    X E[1_{E_X} f(X(T−x))] → α d ∫ f.

Indeed the Poisson mean is log(1/α), so its mass at zero is α. For nonnegative f of positive integral use f as the local conditioning weight, whose factorial moments normalized by its mass have the same Poisson limits. Positive and negative parts handle general f. The differentiable coordinate change from minus-log returns this statement on the original Euler-product scale.

Take Y=ceil(tXK). The absolute localized prefix/final Lipschitz estimate from the prime-cutoff criterion costs O(1/log X) after multiplication by X for Y≥X, so keeping 1_{E_X} in this comparison cannot increase its bound. Consequently the above limit also holds for the prefix through Y. Each selected m is a distinct prefix pattern of weight M(Y)/φ(m), where M(Y)=∏_{p≤Y}(1−1/p). Write u_m=Xk_m/(bm). In the compact interval 1/(bt)≤σu≤1/b multiply the pattern contribution to the rescaled prefix measure by (x+u/X)/(b|u|). This gives exactly M(Y)/|k_m|. The scaled gap-restricted limit has zero endpoint masses. The multiplier is nonnegative there for large X, and converges uniformly there to x/(b|u|). The limsup of the sum times M(Y) is at most αxd log(t)/b. Since log Y∼log X, Mertens gives the claim by decreasing α to 30/43. This bound applies without restrictions on rank, gcd, or the parent defect. It is compatible with logarithmically many fixed-defect entries per dyadic range.

## Uniform approximation from above

For every nonattained x∈(0,1) and every γ<3481/6600, infinitely many squarefree m satisfy 0<φ(m)/m−x≤m^{−γ}. This updates the 43/85 approximation argument with explicit published prime bounds. No assertion of historical novelty is made.

Let A=r/(r−x) for r=φ(m)/m>x. Start with A large and all previous primes below A. This is possible by taking successive primes beyond an arbitrarily large initial cutoff until the first crossing, stopping just before it. The reciprocal prime sum diverges, and at that stage A exceeds or equals the crossing prime. Set u=21/40, β=2−u=59/40. Baker–Harman–Pintz, on printed page 562, explicitly bound π(z+z^u)−π(z) below by a positive constant times z^u/log z for all large real z. Taking z=A+A^u gives ≫A^u/log A choices p with A^u≤p−A≤3A^u. After insertion the new target S=A+A(A−1)/(p−A) is comparable to B=A^β. By differentiation distinct targets are separated by ≫D=A^{2−2u}.

For a fixed v greater than v₀=(123/100−u/β)/2 and sufficiently close to v₀, take the closed prime gaps longer than B^v meeting the range of S. Stadlmann's Theorem 1 bounds the sum of squared gaps with lower endpoints O(B) by O_ε(B^{123/100+ε}). Thus the number and total length of these bad gaps are O_ε(B^{123/100−2v+ε}) and O_ε(B^{123/100−v+ε}), respectively. The candidate targets in their union number at most a constant times the former bound plus the latter bound divided by D. The corresponding powers of A at ε=0 are β(123/100−2v)<u and β(123/100−v)−(2−2u)<u. The second inequality is equivalent to v>23/100 and holds since v₀>23/100. Choose ε small after fixing v. Hence some target avoids every bad gap. It cannot itself be prime by nonattainment. There is a fresh prime S<q≤S+B^v. The updated target is ≫B^{2−v}, and the denominator increases by pq≪A^{1+β}.

Iterate the block, retaining every prime in increasing order since the output target exceeds q for large A. With κ=β(2−v), λ=1+β and arbitrarily small fixed slack, the iterated logarithm inequalities give log m_j ≤ O(1)+(λ+ε)/(κ−ε−1) log A_j by a geometric sum. Since 0<r_j−x≤1/A_j, every γ<(κ−1)/λ follows. Letting v↓v₀ yields the endpoint [β(2−123/200)+u/2−1]/(1+β)=3481/6600, with strict inequality on γ. Exactly as in the previous cylinder proof this excludes an affine remainder of order |h|^s for s>6600/3481 at every nonattained interior point, and attained points already have infinite left slope. An ordinary derivative only asks for an o(|h|) remainder. At nonattained rational x, a bounded m log(m)|r_m−x| cannot hold because b m |r_m−x|≥1.

Sources: [Baker, Harman and Pintz, final displayed estimate on page 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) and [Stadlmann, Theorem 1 on page 1](https://arxiv.org/pdf/2212.10867). The proof uses these results as inputs and does not establish them formally.


For comparison, the prior two-prime argument using Peck's bound with exponent 5/4, together with u=21/40 and v=9/20, already proves every γ<343/660. It gives bad-target exponents 413/800 and 23/100, before an arbitrarily small ε. The resulting κ is 1829/800 and λ is 99/40. [Maynard's statement and explicit attribution to Peck](https://arxiv.org/abs/1201.1787)

For the affine consequence, a cylinder fixing the bits through m² to select exactly the divisors of m has probability M(m²)/φ(m) ≫ 1/(m log m). Its omitted tail has mean ≪1/(m² log m), so a fixed positive fraction falls in [r_m−2/m²,r_m+1/m²]. The affine estimate at the two endpoints would put only O(m^{-2}+m^{-γs}) mass there. Choosing 1/s<γ<3481/6600 gives a contradiction.

The rational weighted bound uses the earlier run's [signed-defect setup](../../20261204T0657Z-erdos50/negative/signed-defect-counting.md), [localized one-band factorial moments](../../20261204T0657Z-erdos50/negative/linked-prime-bands.md) and [prefix coupling](../../20261204T0657Z-erdos50/negative/prime-cutoff-differentiation.md). The updated exponent uses the [two-prime iteration](../../20261204T0657Z-erdos50/negative/all-point-affine-remainder.md). The localized Poisson estimate invokes the short-interval prime number theorem in [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552).
