# Four-dimensional projective lines over arbitrary fields

Let k be any field, E/k an extension, and θ∈E of degree four over k. Suppose

    0=e₁<e₂=1<e₃=4<⋯<eₘ,     eᵢ≤i³,

and suppose the θ^eᵢ represent distinct projective points of one k-plane in E. No finiteness or primitive order is required. The following upper bounds are sharp when the coefficient field and extension may vary within the indicated characteristic range.

| Characteristic | Maximum m | Example |
|---|---:|---|
| 0 | 3 | θ⁴=θ+1 over Q |
| 2 | 9 | The F8 trace in SingerUniform014 |
| 3 | 10 | The F9 trace in SingerUniform014 |
| At least 5 | 5 | F13, z=−4, exponents 0,1,4,25,44 |

The last example is a proper multiplicative subgroup of the finite projective Singer group. The maximum there drops to four if the step must generate the entire projective group, as established in `SingerUniform014.md`.

The plane through 1 and θ equals span(1,θ). Thus θ⁴=aθ+b. Here b=0 would lower the degree to at most three, and a=0 would identify the distinct projective points with exponents zero and four. Put z=a⁴/b³ and u=(a/b)θ. All power classes are preserved under the change, and u⁴=z(u+1).

If z is algebraic over the prime field in positive characteristic p, let F=Fp(z). The degree of u over F is at least four, since extending scalars to k gives degree four; its quartic equation gives equality. Every power of u therefore has coordinates in F on the basis 1,u,u²,u³, and this basis stays independent over k. A power belongs to span(1,u) over k exactly when its last two F-coordinates vanish. Two nonzero powers represent the same k-projective point precisely when their quotient is scalar; by the same coordinate argument a power is scalar over k exactly when it is scalar over F. Thus both the occupied integer sites and the first projective return are exactly those in the small field F. Primitivity was needed only for the stronger conclusion k=F in the finite primitive case.

If z is transcendental in characteristic p, the coefficient equations must both be identically zero as polynomials in z. At fourth rank r≤64, only the four identically-zero cases in the exact resultant table survive: p=2,r=16 or 64, and p=3,r=13 or 40. All remaining characteristics have no fourth rank in this transcendental case. In characteristic 2 the complete intrinsic list through 216 is 0,1,4,16,64. A sixth rank already requires a nonidentically zero equation. In characteristic 3 the corresponding list through 343 is 0,1,4,13,40,121, excluding a seventh transcendental rank. These are direct recurrences over Fp[Z], including the exponents not selected by the row.

In characteristic zero, the 52 compatible fourth-rank pairs have nonzero integer resultants. Their normalized coordinate polynomials therefore have no common root over any field of this characteristic. The example X⁴−X−1 is irreducible over Q: modulo 2 it has no linear root and has remainder 1 modulo the sole irreducible quadratic X²+X+1 (indeed X⁴≡X modulo that quadratic). Its degree-four root gives three distinct points represented by 1,θ,1+θ.

For finite algebraic z in characteristic at least five the tower computation in `verify_singer_uniform_014.mjs` retains every irreducible U⁴−zU−z before it tests generator order. The unique five-term parameter is F13,z=−4. It has no sixth eligible integer and no projective repeat through the fifth one. All other such parameters have at most four eligible sites. The characteristic-two and characteristic-three maximizing traces already have full order, so allowing arbitrary steps leaves their maxima unchanged.

This classifies the projective-power construction for the fixed first three exponents over arbitrary coefficient fields. It imposes no restriction on unrestricted B₃ sequences outside that construction.
