# Quantitative restrictions without a cube root of unity

Work in the three-block polynomial graph of QuadraticCubicFlagObstruction.md, over the prime field of characteristic p>3. Let m,w_m,c_m be the dimensions of the parameter, quadratic span and cubic span. Write e_m=w_m−m, S_m=m+w_m+c_m, and let T be the symmetric trilinear polarization of the cubic block. As before, each field prefix gives an initial segment of the integer chart, the retained parameter density is above 3/p, and the full vector graph is B₃. The same conclusions apply with full retention. They concern the genuine ordinary integer liminf whenever the resulting integer row is itself B₃.

## A radix threshold valid in every characteristic greater than three

The exact Schur zero count gives 3c_m≥2m. Thus

    3S_m ≥ 8m+3e_m.

At radix b≥p the last integer in the prefix of n_m≤p^m sites has a_(n_m)≥b^(S_m−1). Consequently the cubic rank price is at least

    b^(e_m−1) (b^(8/3)/p³)^m.                               (1)

If b⁸>p⁹ this grows exponentially on every single flag level. At the endpoint b⁸=p⁹, or above it, every fixed price holds at most O(log M) times among the first M flag levels by the spacing theorem. The endpoint statement also expresses the exact real exponent of the displayed lower estimate. For examples, the ordinary uniform carry guard b=3p−2 satisfies the strict inequality for every prime 5≤p≤6500: (3−2/p)^8>p for this range (the logarithmic derivative of (3−2/t)^8/t has the sign of 6−t for t≥5, and the exact endpoint checks at 5 and 6500 both give a ratio greater than one). One can instead check the exact integer inequality at any selected prime. No universal optimality of this threshold is asserted.

## One trilinear slice with bounded kernel suffices at the unguarded radix

For s in Sym²(V), set T_s(v)=T(s,v), extending T linearly in its first two slots. Suppose there is a fixed s with dim ker(T_s)≤k. It lies in Sym²(V_j) for sufficiently large fixed j. Then T_s(V_m)⊂span C(V_m) for m≥j by polarization in characteristic >3. Hence c_m≥m−k at all these levels, and

    a_(n_m)/n_m³ ≥ p^(e_m−k−1).

The same logarithmic return bound now applies for all b≥p, regardless of roots of unity. The proof also works if for each m some s_m∈Sym²(V_m) has kernel on V_m of dimension ≤k, with no fixed choice of s.

In particular this covers a field-cube coordinate (or any fixed finite-nullity linear projection of it), even when Q is an unrelated nonsingular quadratic form. For a fixed nonzero input x₀ the map v↦x₀²v is injective. A fixed nonzero scalar, an invertible parameter transformation, or a bounded-dimensional kernel in the output changes the lower dimension by at most that kernel bound. Only one component of the cubic block is needed.

Conversely, if the entire chart at b=p had cubic price bounded by D, then S_m≤3m+1+log_p(D). For every m and simultaneously every s∈Sym²(V_m),

    dim ker(T_s on V_m) ≥ e_m−1−log_p(D).

This includes linear combinations with coefficients that depend on the level. The bilinear spacing bound yields ≥M^(1/2−δ)−O_D(1) nullity for all these maps on all but O(M^(1−2δ)) levels m∈[M,2M]. In particular every fixed slice on the infinite union must have infinite-dimensional kernel. The Schur count also forces e_m≤m/3+O_D(1) on every level of such a hypothetical chart.

## A field-square coordinate suffices even with an arbitrary cubic block

Suppose one coordinate projection of Q is the field square after an injective linear identification of V with a subspace of a field K over F_p, followed by a fixed output linear map of kernel dimension k<∞. The image of the quadratic block spans at least dim(span V_m²)−k by polarization. The all-field nested power-span theorem (NestedMomentFlagGrowth.md, h=2) gives limsup_m dim(span V_m²)/m≥2. It follows that

    limsup_m S_m/m ≥ 1+2+2/3 = 11/3.

Thus at all radices b≥p there are arbitrarily long bands of dimensions on which the price grows exponentially with m. Indeed choose a large m with w_m≥(2−ε)m and use w_n≥w_m for n between m and (1+η)m. Since S_n≥(5/3)n+w_m, any fixed sufficiently small ε,η leaves S_n/n strictly above 3 throughout the band. This conclusion applies even at nonsplit primes with an unrelated vector-valued cubic. It uses the field structure of just one quadratic output component.

These are deductions from the verified dimension arithmetic and the written form/power-span arguments. The unrestricted integer problem and the arbitrary unguarded nonsplit polynomial chart remain open.
