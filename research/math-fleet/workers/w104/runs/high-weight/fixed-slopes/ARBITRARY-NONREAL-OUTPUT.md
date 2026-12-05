# A single-prime decision for arbitrary non-real outputs at fixed slope

Fix a≥1, put B=2a+3 and N_a=a²+4a+2, and consider f(x)=x^(aQ−a−1) over GF(Q²) with Q=2^m and m odd. A certificate of six distinct inputs at *any* non-real derivative output in *any* prime half-degree P>N_a gives a non-real six-input fiber in every odd half-degree m with

    2^m ≥ 16 B^26.

This includes witnesses with repeated relative input traces and outputs outside the special trace-one line. No reduction to smaller binary weight is used.

Use independent binary output coordinates β,γ with b=β+γω and c=β+γ(ω+1) in the quadratic-constant splitting model of GENERAL-SMOOTH-DESCENT.md. On the open γ≠0, b and c are generically nonzero and different. Take three copies of the two cleared equations with the same pair β,γ. This gives six polynomials of degrees at most B in affine eight-space. At actual witnesses none of the input coordinates u,v is a pole and each non-real derivative has nonsingular two-by-two Jacobian. At the certificate the total six-by-six input minor is invertible. The incidence scheme is smooth of dimension two there, and is étale over the two-dimensional output space there. Its unique irreducible arithmetic component dominates the output plane.

Over the generic field GF(4)(β,γ), the same T-resultant has residual degree N_a. In the previous proof γ=1 was used only to make b+c≠0. Here b+c=γ likewise gives the nonzero resultant at T=1, coprimality of the leading forms at infinity and the distinct simple unit roots 1/b,1/c in the T=0 argument. The generic function field of the surface therefore has no prime factor larger than N_a in its finite constant degree. At the degree-P witness the regular local ring is integrally closed and embeds its finite constants into its residue field. Hence the component has constant field GF(2), so it is a geometrically integral surface V of degree δ≤B^6 by affine Bézout.

Delete γ=0 and T_i=0 for the three inputs. To exclude x_i=x_j and x_i=x_j+1 for any two of the three representatives, choose for each of those six identifications one binary-coordinate linear equality which fails at the given witness. The corresponding hyperplane thus does not contain V. There are at most ten deleted hyperplanes altogether. Each cuts a closed set of dimension at most one and degree at most δ. Its GF(Q)-rational population is at most δQ: on each nonconstant geometric irreducible affine curve, a nonconstant original coordinate gives at most Q possible rational values, with at most the curve degree in each fiber, and a zero-dimensional component contributes at most its degree. This bound also applies if some component is not defined over GF(Q).

Cafure and Matera's explicit Lang–Weil bound gives

    |#V(GF(Q))−Q²| ≤ (δ−1)(δ−2) Q^(3/2) + 5δ^(13/3) Q

for Q>6δ² in dimension two. Therefore for Q≥16B^26 the total possible loss, after division by Q² and including all deleted points, is bounded above by

    δ²/√Q + 5δ^(13/3)/Q + 10δ/Q
       ≤ 1/(4B) + 5/16 + 10/(16B^20) < 1.

The remaining rational point has a genuinely non-real output and three disjoint input pairs. The original theorem and the explicit field-size hypothesis are in A. Cafure and G. Matera, *Improved explicit estimates on the number of solutions of equations over a finite field*, Theorem 7.1. [Original paper](https://doi.org/10.1016/j.ffa.2005.03.003)

A finite decision follows at fixed a. Choose one prime P>N_a with 2^P≥16B^26 and determine by exhaustive evaluation whether a non-real six-input fiber exists at P. If it does, the theorem proves the eventual positive existence of an obstruction in every odd m above the bound. If it does not, then there cannot be a non-real six-input fiber at *any* odd prime p>N_a: a witness at that p would force one at the chosen P. This is a decision theorem for this property at fixed slope. It yields no uniform computationally practical cutoff as a itself varies with the ambient degree, and it leaves open whether a given unit slope has such a witness until an actual calculation or separate proof is supplied.
