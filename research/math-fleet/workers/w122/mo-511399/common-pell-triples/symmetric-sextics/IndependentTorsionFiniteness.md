# Effective finiteness after independent two-torsion translations of the seven sections

Only finitely many rational parameter values of the progression family can place two distinct prescribed sections on the same positive integral chart after **independent** choices of rational two-torsion translation for the two points. The exceptional parameter set is effectively computable. This holds for all rational affine origins and scales. In particular, searching for six marks among the seven independently shifted sections reduces to a finite problem. The proof does not supply the final exceptional parameter list. [Seven sections](ProgressionFive.md) · [Every unshifted mark excluded](NoPrescribedIntegralMark.md)

Use primitive 0<m<n with t=m/n and homogeneous branch values 0,E,F. Put p=min(E,F), q=max(E,F), so q≥n¹⁶. An unshifted section is already excluded. For each of the other 21 coordinates apply the usual two-torsion formula

    Z′=r+(r−s)(r−w)/(Z−r),

where r,s,w are the three roots in some order. After cancellation over ℚ[t], write the value as N(m,n)/D(m,n) with coprime integral binary forms of degrees L+16 and L. Here L=4 or 16. The two forms have no common projective root and their degrees in t attain the stated homogeneous degrees. Thus the integer gcd of their values at any coprime (m,n) is bounded by a constant, for instance by their nonzero homogeneous resultant. This also applies to pairs after a common binary factor is divided out.

For a sequence of admissible points on a named translated section with n→∞, the parameter t must approach the zero set of D(t,1). To see this, first sharpen the gap lower bound to q−p≥c n¹⁴ for an absolute effective c>0. The homogeneous gap factors have total degree sixteen, including n. All factors are distinct and of degree at most two. At any t in the compact interval [0,1], at most one dehomogenized factor can vanish. In a neighborhood where all other normalized factors are bounded below, their integer product has absolute value at least a constant times n¹⁴; the remaining integer factor is nonzero and has absolute value at least one. A finite cover of the interval proves the bound. The rational polynomials are explicit, so isolating the real roots gives an effective cover.

For N/D in lowest terms eligibility requires q(q−p)D²<pN. Restoring the original forms changes the estimate by at most their fixed gcd bound. Thus (q−p)|D(m,n)|²≤C n^(L+16). If D(t,1) stays separated from zero then |D(m,n)|≥c′nᴸ, giving n^(L−2)≤C′. Since L≥4 this is a finite range. This also shows that two coordinates with no common pole can be simultaneously eligible, even on different charts, at only effectively finitely many parameters: the maximum of the two normalized absolute denominator polynomials has a positive computable minimum on [0,1].

It remains to consider translated sections with a common pole. Across distinct labels there are exactly ten such pairs. In four their binary numerators are coprime, in two their common polynomial factor has degree four, and in four it has degree sixteen. A common origin ρ>q must divide both coordinates rationally, since its two coordinate ratios are positive integers. For rational numbers in lowest terms, the largest such common divisor is gcd of the numerators divided by the lcm of the denominators. On dividing out the common binary numerator factor of degree h, the resultant bound gives gcd of the integer numerators at most C nʰ. Thus the six cases h≤4 are bounded immediately because q≥n¹⁶.

Each case h=16 includes the seventh section translated by the root zero. Its reduced denominator before specializing, up to a fixed nonzero constant, is

    (m²−2mn−n²)⁴ (m²+2mn−n²)⁴.

The two distinct quadratics cannot vanish at the same point of [0,1]. At least one has absolute value ≥c n² and the other has nonzero integer absolute value ≥1. The reduced numerical denominator, after its uniformly bounded gcd cancellation, is therefore at least c′ n⁸. The common rational divisor of the two marked abscissas is now at most C n¹⁶/(c′n⁸), still smaller than q beyond an effective bound. This proves finiteness in the last four cases.

In every case, the constants arise from integer polynomial coefficients, nonzero resultants, and positive minima of explicit polynomials on compact semialgebraic sets. Once a numerical parameter bound is chosen, each marked abscissa has only finitely many possible first factors 2≤k<Z/q. Direct divisibility decides the complete remaining finite search.

Run `python3 verify-independent-torsion-poles.py` with SymPy for the 21 reduced coordinates and the common-factor degrees.
