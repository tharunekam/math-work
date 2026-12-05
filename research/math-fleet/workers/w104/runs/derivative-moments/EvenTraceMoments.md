# A second proof of the even coprime case

Use the notation of ANTIPODAL-CUBICS.md. Assume m is even, m ≥ 4, 1 ≤ k ≤ m−2, gcd(k,m) = 1, and gcd(k+1,m) = 2. Set e = m−k, ρ = 2ᵉ, N = 2ᵐ, and P(u) = u^(2−ρ) + u on GF(N)×.

If the normalized derivative were at most four-uniform, the heavy trace slices outside 0 and 1 would give N/2−2 distinct values U of absolute trace one. Indeed the kernel at trace zero is GF(4), so its unique pair outside GF(2) is removed from the N/2−1 nonbinary translation pairs. The remaining pairs have distinct heavy slices, and the transversality argument forces their U values to have trace one. The projective group on these remaining inputs has six-element orbits, since all exceptional points of degree at most two have been removed. In each orbit the three U values have equal P and reciprocal weights summing to zero.

Let u and v be the two omitted trace-one elements. For every integer j ≥ 0 the weighted sum Sⱼ = Σ Tr(z) P(z)ʲ/z over nonzero z therefore equals P(u)ʲ/u + P(v)ʲ/v, with the convention that the zeroth power is one. The multiplicative-group power sum gives S₀ = 1 from the trace exponent 1. For j = 1, the required trace exponents modulo N−1 would be 0 and ρ−1. For j = 2 they are N−2 and 2ρ−3. As 2 ≤ e ≤ m−1, none of these residues is a power of two smaller than N. Thus S₁ = S₂ = 0.

Write x = 1/u, y = 1/v, A = P(u), B = P(v). The three equations are x+y=1, xA+yB=0, and xA²+yB²=0. Subtracting A times the second from the third gives yB(B+A)=0. If B=0, then A=0. Otherwise A=B and the second equation gives A=0 again. But a nonzero element z satisfying P(z)=0 must satisfy z^(ρ−1)=1. Coprimality of e and m implies that z=1, whereas 1 has trace zero. This contradiction gives a derivative fibre of size at least six.
