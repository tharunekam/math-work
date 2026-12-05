# Degree-four projective lines starting 0,1,5

Over any coefficient field k, let θ have degree four and let distinct projective powers with exponents 0=e₁<e₂=1<e₃=5<⋯ lie in a single projective line with eᵢ≤i³. There are at most six terms. The F5 chart [0,1,5,25,39,125] attains six with full projective order 156. A nonprimitive F8 example [0,1,5,21,85,146] also attains six. In characteristic two no primitive finite-field Singer chart contains 0,1,5, even without rank deadlines.

## Reduction to one parameter

Write θ⁴=Aθ³+Bθ²+Cθ+D. The last two coordinates of θ⁵ must vanish since the plane is span(1,θ). They are A²+B and AB+C, giving B=−A² and C=A³. If A=0, θ⁴ is scalar and exponents one and five coincide projectively. With u=θ/A and z=D/A⁴ one obtains

    u⁴=u³−u²+u+z,     u⁵=(1+z)u+z.

Here z≠0 by degree four, and z≠−1 by distinctness. Multiplication by u sends (v₀,v₁,v₂,v₃) to (zv₃,v₀+v₃,v₁−v₃,v₂+v₃). Therefore each exponent n gives two explicit integer polynomial equations in z; factors z and z+1 may be removed. If z is algebraic over Fp, u already has degree four over Fp(z) because its degree cannot increase after extending scalars to k. The basis 1,u,u²,u³ over each field gives identical plane-membership and projective-return tests. In a full finite primitive chart Fp(z)=k by the norm argument of SingerUniform014.

## Exact fifth- and sixth-rank search

The fourth exponent r is at most 64 and the fifth s at most 125. Since distinct points on a degree-four plane are B₃ via unique factorization of products of at most three linear polynomials, only ordinary B₃-compatible [0,1,5,r,s] need consideration. The verifier calculates the two Sylvester resultants for the coordinates at r and s. Every applicable fourth-rank resultant is nonzero, so no characteristic-zero row reaches four. A finite characteristic must divide the gcd of the two integer resultants. This leaves 1,468 fifth-rank pairs with nontrivial gcd. Their 297 distinct gcds have 28 distinct prime divisors. Factorization is certified by recursive Lucas witnesses.

There are 2,146 modular simultaneous gcd tests and 32 finite nontrivial parameter factors. The only identically-zero fifth-rank cases are (r,s,p)=(21,85,2) and (25,125,5). For p=2 the complete intrinsic list of positive universal exponents through 216 is 1,5,21,85, and for p=5 it is 1,5,25,125. Every sixth-term row therefore needs at least one nonuniversal exponent ≤216, excluding transcendental z. Factoring all such gcds brings the union of algebraic parameter candidates to 35.

Only three normalized quartics are irreducible over their minimal parameter fields. For F5 with z=−3 the row is [0,1,5,25,39,125], with first scalar return at 156. For F5 with z=−4 the row is [0,1,5,25,47], with return at 78. For F8 with Z³+Z+1=0 the row is [0,1,5,21,85,146], with return at 195. In all other positive characteristics there is no fifth rank. Running `node verify_singer_uniform_015.mjs` regenerates the exact certificates and tower equations. A complete Lean kernel check of the classification is pending.

## Primitive characteristic-two obstruction

In characteristic two the normalized equation is u(u+1)³=z, so the projective step is a cube. For q=2ᵈ with d odd, 3 divides v(q)=1+q+q²+q³. A cube cannot generate this cyclic projective group.

For d even, F4 is contained in Fq. Put y=1/(u+1); then zy⁴+y=1. Choose ξ with ξ³=1/z. The four distinct roots of the displayed equation form y+ξF4, since the homogeneous linearized polynomial has kernel ξF4 and derivative one. The q-Frobenius permutes these roots. In the F4 coordinate it acts by c↦δ+ηc for δ∈F4 and η=ξᑫ/ξ∈F4×. For η=1 this is a translation of order at most two. For η≠1 the map has a fixed point and is conjugate to multiplication by η, of order three. Neither has a four-cycle. As u and y generate the same field, no degree-four u is possible for even d.
