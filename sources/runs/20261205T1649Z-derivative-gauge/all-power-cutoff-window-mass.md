# Polynomially smooth Euler denominators fill every shrinking interval with mass

Let K be a compact subinterval of (0,1) and let t>0 be arbitrary. Set H=1/h, P=H^t, D_P=∏_{p≤P}p^{B_p} with independent Pr(B_p=1)=1/p, and R_P=φ(D_P)/D_P. There exist finite B,C>0 and c>0, depending on K,t, such that uniformly for x∈K, either sign, and all large H,

    Pr(0<±(R_P−x)<h, D_P≤H^B) ≥ c h/(log H)^C.                     (1)

Thus for every A>0, even at scale P^(−A) every interior interval receives the indicated mass using primes only up to P and denominators polynomial in P. The constants depend on A. The same finite patterns account for at least the corresponding mass of the full Euler law after imposing an independent small-tail event. This is a paper proof about the actual totient distribution. The existence of a finite positive derivative is still open.

## Prime exponential sums

Write w(p)=log(p/(p−1)) and e(z)=exp(2πiz). For fixed compact 0<l<r, every δ>0 and every M>δ there exists γ=γ(δ,M)>0 such that, for Q^δ≤|ξ|≤Q^M, every fixed smooth bump supported in (l,r) satisfies

    |Σ_p b(p/Q)e(ξ Q w(p))/(p−1)| ≪_{δ,M,l,r,b} Q^(−γ)/log Q.       (2)

The exponent can be chosen independent of the positive fixed band endpoints and bump. One can use the same absolute estimate for any subinterval of the fixed band with sharp endpoints. A proof using Vaughan's identity and the classical higher-derivative test is provided in the companion note prime-reciprocal-exponential-sum.md. The frequency range is polynomial. No estimate up to exponential frequencies is used.

## A terminal step with several distinct primes

We claim that for each fixed A>0 there is an integer k such that the following holds. If η→0 with Q^(−A)≤η, and z stays in a fixed sufficiently small neighborhood of 1, then there are disjoint fixed prime bands Q[l_i,r_i], with l_i>1, on which

    Σ_{p_i in their respective bands, |Σ_i Q w(p_i)−z|<η}
       ∏_i 1/(p_i−1)  ≫_A η/(log Q)^k.                              (3)

Take a fixed small δ>0, for example 1/10. Choose M>A+2 and then k>M/γ(δ,M)+2, increasing it to at least 3. Take k distinct real c_i near k, rescaled by one positive factor so that Σ 1/c_i=1 and min c_i>1. Choose disjoint small open intervals around them and smooth nonnegative bumps b_i≤1, positive in their interiors. Normalize each discrete measure of atoms Qw(p) and weights b_i(p/Q)/(p−1) to a probability ρ_i. Its normalizer is ≍1/log Q. The PNT gives weak convergence to a probability whose smooth compactly supported density f_i is obtained by pushing b_i(y)dy/y forward under y↦1/y. The continuous convolution f=f_1*⋯*f_k is positive near 1.

Here are the details permitting smoothing at a width much smaller than an individual prime spacing. Choose a real even smooth compactly supported Fourier multiplier equal to 1 on [−1,1] and zero outside [−2,2]. Its inverse Fourier transform K is Schwartz with integral 1 and may be signed. Put V=Q^δ, K_V(y)=V K(Vy). Uniformly in z,

    (ρ_1*K_V)(z) = f_1(z)+o(1).

To verify this, first restrict V(z−u) to a fixed bounded interval and divide it into cells of a fixed small mesh. In the interior of the prime band, each transformed cell corresponds to an interval of p-length ≍Q/V, where the uniform short-interval PNT of Guth–Maynard applies since 1−δ>17/30. The smooth change of variables u=Q log(p/(p−1)) has the same scaled density as u=Q/p up to o(1), uniformly on the band. The bump extends smoothly by zero, so the same cell count with an upper estimate handles clipped endpoints. The contributing absolute mass in every unit cell of V(z−u) is O(1/V), also at the endpoints, by bounding it with a full interval. Summing against the Schwartz tail makes the discarded part uniformly small. Let Q increase first, then let the mesh decrease and the bounded interval expand. This proves the uniform approximate-density assertion, including the sign of K. Weak convergence of the remaining k−1 measures, with uniformity under translating the fixed smooth f_1, now gives ρ*K_V=f+o(1), where ρ is their full convolution.

Choose a nonnegative smooth function ψ supported in (−1,1) with integral one, and ψ_η(y)=ψ(y/η)/η. The coarse expression ρ*K_V*ψ_η tends uniformly to f near 1. The absolute difference from ρ*ψ_η is bounded by the Fourier integral of |1−K̂(ξ/V)| |ψ̂(ηξ)| ∏|ρ̂_i(ξ)|. It vanishes on |ξ|≤V. On V≤|ξ|≤Q^M, (2) bounds the integral by O(Q^(M−kγ)). Above Q^M its Schwartz bound is O_N(η⁻¹(η Q^M)^(1−N))=o(1) for sufficiently large fixed N. Thus ρ*ψ_η is bounded below there. Since ψ_η≤‖ψ‖∞/η and is supported in a window of radius η, unnormalizing gives (3).

## Steering into the terminal range

Choose 0<u<v<min(t,1). In the tree of [polynomial-denominator-window-mass.md](polynomial-denominator-window-mass.md), choose 17/30<a<b<1 so near one that (2−a)u<v. At a prefix ratio r>y, where y is the midpoint of the target signed window, put g=r−y and Q=r/g. Start from one of the uniformly bounded seeds from that note. While Q<H^u, branch on all p∈[Q+4Q^a,Q+Q^b]. Each child satisfies cQ^(2−b)≤Q'≤C Q^(2−a), exceeds the prime just selected, and stays above the midpoint. At stopping H^u≤Q≤H^v. Since log Q grows geometrically, the product of the earlier selected primes is at most H^O(1).

For the terminal step z=Q log(r/y)=Q log(Q/(Q−1))=1+O(1/Q). Choose η=Qh/16. This tends to zero and is at least Q^(−A) for a fixed A>1/u. Formula (3) supplies k more primes whose multiplicative product of Euler factors times r differs from y by <h/4, using that exp(−s) is 1-Lipschitz for positive s. They are larger than all earlier primes; their fixed disjoint bands lie below H^t for large H because Q≤H^v. Their product is polynomially bounded in H. The total terminal odds are ≫hQ/(log H)^k ≫ h/(g(log H)^k). The steering leaves are prefix-free. Distinct tuples on a leaf have distinct prime sets since the bands are disjoint.

Choose β>0 with ∫_a^b(2−s)^β ds>1. The steering identity in the earlier proof gives Σ_p (p−1)⁻¹(g/g_p)(log(1/g_p)/log(1/g))^β≥1 at all large prefixes. At a terminal parent log(1/g)≤log H+O(1), so backward induction transports the lower bound c(h/g)(log(1/g))^β/(log H)^(k+β) to the seed. Enforcing the exact patterns through P multiplies all odds by ∏_{p≤P}(1−1/p)≫1/log H. This proves (1). For the full measure, suppress all further marks through max(P,H²) at a fixed positive limiting probability, then use the O(H^(−2)) tail expectation to absorb the remaining shift within h/4.

## Consequence for the entropy of actual finite ratios

The matching unconditional Rényi conclusions in [unconditional-prefix-renyi.md](unconditional-prefix-renyi.md) now hold for every fixed t>0. Prescribe any top-band pattern on [P/log P,P]. Its multiplicative effect is 1+o(1) uniformly. Apply (1) at any smaller fixed exponent t'∈(0,t) to the shifted windows, adjusting constant radii or taking an interior subinterval of length h/2. It provides a squarefree completion with all prime factors below H^{t'} times a fixed constant, denominator at most H^B, and the necessary sign. The rest of the entropy proof is unchanged. For each fixed 0<q<1 the resulting entropy is asymptotic to P^(1−q)/((1−q)^2 log P); at q=0 it is asymptotic to π(P)log 2. Neither formula controls the probability carried by a polynomial-size list.
