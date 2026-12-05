# Finiteness in each rational isogeny class

**Theorem.** Fix a rational isogeny class of elliptic curves. There are only finitely many quadruples of positive integers (a,b,c,n) with a<b<c for which the smooth projective curve

    y²=(1+ax)(1+bx)(1+cx)

belongs to this isogeny class and has a rational point above x=n. Since the product at n is integral, its rational square root is an integer. Coefficients may have any common divisor, and both the coefficients and input range without a height cutoff.

## A necessary denominator bound

First fix a rational isomorphism class. If a model occurs, the elliptic curve has full rational two-torsion. In one fixed rational affine coordinate on its quotient by negation, put the finite branch values at 0,p,q with integers 0<p<q. This can be done by subtracting the least branch value and clearing denominators. An elliptic-curve isomorphism preserves the point at infinity, so it gives an affine map on these quotient coordinates. Indeed the coordinate has its only pole at infinity, of order two, and the functions with pole divisor bounded by twice infinity are spanned by the constant and the coordinate.

For one model let u be the image of its input zero, and T the image of its marked positive input n. If the affine map is increasing, T>u>q, because the three original roots are negative. In the decreasing case replace the fixed coordinate by its reflection q−T and the middle root by q−p. It suffices to consider these two fixed charts. The integer ratios (T−e)/(u−e), for e=0,p,q, are the three numbers 1+an, 1+bn, 1+cn, possibly permuted. In particular

    k=T/u≥2,     j=(T−p)/(u−p)>k

are integers. Write T=N/D in lowest terms, with D>0. Then qDk<N, and

    (j−k)(N−pDk) = pDk(k−1).

Since gcd(N−pDk,D)=1, the positive integer E=N−pDk divides p k(k−1). Positivity and the condition N>qDk give

    (q−p)Dk < E ≤ p k(k−1) < p k².

Cancel k and multiply by qD. The result is the strict denominator bound

    q(q−p)D² < pN.

## Finiteness

The archimedean form of Siegel's theorem implies that log⁺|T|/h(T) tends to zero for rational points of increasing height on the fixed elliptic curve, where h(N/D)=log max(|N|,D). This also holds for each fixed rational affine change of a Weierstrass coordinate. Here T>q implies h(T)=log N. The denominator bound gives log T > (log N)/2 + log(q(q−p)/p)/2. These two inequalities force bounded height, so only finitely many T can arise. This applies also when the fixed curve has finitely many rational points. The stronger archimedean assertion is needed because the denominators D can vary. [Silverman, The Arithmetic of Elliptic Curves, second edition, Chapter IX, Theorem 3.1 and Example 3.3, pp. 276–279](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

For each such T, the range 2≤k<T/q is finite. It fixes the origin u=T/k. All three integer factors are then fixed. The positive integer n must divide every factor minus one, and once n is fixed the coefficients are determined. The two orientations together give finiteness in a rational isomorphism class.

A rational isogeny class contains at most eight rational isomorphism classes by Kenku's theorem. Taking this finite union proves the stated result. Thus any infinite family of distinct marked models must pass through infinitely many rational isogeny classes. This proves a finiteness statement for the construction of marked models; it leaves existence of a single model with six different marks open. [Kenku, Journal of Number Theory 15 (1982), 199–202](https://doi.org/10.1016/0022-314X(82)90025-7)
