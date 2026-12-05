# All finite affine cubic charts starting at ranks 0,1,4

Fix any finite field K of order q, a generator α of F_(q³)*, and an affine K-line through 1 outside K. Assume the logarithmic chart contains exponent positions 0,1,4 and take increasing nonnegative exponents from one period. Under the one-based unit deadlines a_i≤i³, at most five chart points can occur. More precisely:

* In characteristic two the maximum is five, attained by [0,1,4,16,64] at q=64.
* In characteristic three there is no such primitive chart containing the three specified positions.
* In characteristics at least five the maximum over all fields is five, attained by [0,1,4,37,114] at q=5.

This result has no upper bound on q. The [finite numerical sweep](AffineBoseCubicRankStarts.md) has no prescribed beginning but restricts q≤128. The present argument allows unrestricted field size at a prescribed beginning.

## Passing from the affine line to a quartic quotient

The line must be 1+(α−1)K. Membership of exponent 4 gives α⁴=Aα+1−A for A∈K. Put z=A−1. The cases z=0 and z=−1 would give order dividing three or four, respectively, whereas q³−1≥7. Dividing the relation by α−1 gives the irreducible cubic minpoly
[
                   f_z(X)=X^3+X^2+X-z .
]
It is coprime to X−1: α has cubic degree and f_z cannot have 1 as a root. The normalized quartic is (X−1)f_z=X⁴−(z+1)X+z. For any exponent t, membership α^t=1+c(α−1) is equivalent to the remainder of X^t modulo this quartic being affine linear in X. Indeed a linear remainder is also evaluated at the extra root 1, forcing its constant term to be 1 minus its linear coefficient. Conversely the affine identity at α and at 1 makes the quartic divide the polynomial difference.

Put U=−(z+1)X/z and w=−(z+1)⁴/z³. In this normalization the quartic becomes h_w(U)=U⁴−w(U+1); affine-linear remainders are preserved by the change of scale. The normalized quartic has factor degrees (1,3) over K. If r denotes its one root in K and γ an extension root, then α=γ/r for a choice of conjugate. The order of α is exactly the order of the class of U in (K[U]/h_w)^* modulo the scalar subgroup K^*. The Chinese remainder isomorphism sends U to (r,γ), so a power is scalar exactly when (γ/r) to that power equals one. This is the (1,3) factor case of the polynomial tested in [the projective quartic branch](QuarticChartResultant.md); that branch needed h_w irreducible instead.

In characteristic three the discriminant of f_z is z, because its integer expression is −27z²−14z−3. Frobenius cyclically permutes the three roots of an irreducible cubic and so fixes their nonzero Vandermonde product. Hence its discriminant is a square in K. But z is the norm of α; the norm of a primitive element of F_(q³) generates K^*, whose generators in odd characteristic are nonsquares. This contradiction excludes the whole characteristic.

## Finite elimination and the order checks

The normalized quartic remainders are shared literally with [the exact all-field parameter certificate](singer-uniform-014.json) and its [generator](verify_singer_uniform_014.mjs). The fourth rank cannot precede 13 under the ordinary B₃ condition on 0,1,4. The certificate factors each necessary resultant for 13≤r≤64 and the surviving parameter polynomials modulo every prime factor. In characteristic at least five each fourth rank forces one of the finite parameters. In characteristic two the free exponents are 1,4,16,64 through the sixth deadline 216. A sixth point requires a nonfree exponent by that deadline and hence one of the listed exceptional characteristic-two parameters. The analogous characteristic-three list is unnecessary after the discriminant argument.

For a listed w, the field K must equal K₀=F_p(w). To verify this, over K₀ let π be the Frobenius permutation of the four roots. Separability holds as h_w has type (1,3) over K. Some power of π has type (1,3), and the only permutations on four objects whose orders are divisible by three are themselves three-cycles. One root is already in K₀ and all others lie in its cubic extension. Thus γ/r belongs to F_(|K₀|³), while its required order is q³−1. This forces q≤|K₀| and hence equality.

The [affine verifier](verify_bose_affine_014.mjs) reimplements the finite arithmetic and starts from all 124 parameter records. Over K₀, type (1,3) is equivalent to U^(q³)=U and U^q≠U in the quartic quotient: the first equality makes h_w a square-free product of factors of degrees dividing three, and the second excludes complete splitting. There are 41 such records. Repeated multiplication by U checks all line hits until the next rank deadline fails, stopping at a scalar projective power because that is the affine period. Among the records, precisely three reach five or more ranks:

| q | admissible powers prior to testing the generator | generator test |
|---:|---|---|
| 5 | 0,1,4,37,114 | Order 124 |
| 16 | 0,1,4,16,64,114,256 | Order divides (16³−1)/3 |
| 1024 | 0,1,4,16,64,135,256 | Order divides (1024³−1)/3 |

The q=5 parameter is w=−2. The [machine-readable receipt](receipts/affine-bose-014-uniform.json) gives the reductions of U^((q³−1)/p) for every prime divisor p of each of the three candidate orders. For the generic characteristic-two attainment at q=64 use the field F₂[X]/(X¹⁸+X⁵+X²+X+1) and α=X^31337. In the convention of [the full prime-power replay](verify_affine_bose_prime_powers.js), the normalized line identifier is 2774 at each of exponents 1,4,16,64. The field generator X has order 262143 and gcd(31337,262143)=1. The five displayed positions meet all five deadlines.

The restriction concerns the affine chart itself. Its early integer sites can be extended by integers outside the chosen chart, and ordinary infinite B₃ sequences are not required to lie on any single affine chart.
