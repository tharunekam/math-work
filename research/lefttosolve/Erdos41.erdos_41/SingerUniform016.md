# No five-point quartic projective cube prefix starting 0,1,6

Let θ have degree four over any field k. Suppose its projectively distinct powers with increasing exponents eᵢ lie on a line, start 0,1,6, and satisfy eᵢ≤i³. Then there are at most four terms. This is sharp: over F5 there is an example [0,1,6,31] of projective period 39, and over F7 an example [0,1,6,32] of period 80. No primitivity assumption is needed for the upper bound.

Write θ⁴=Aθ³+Bθ²+Cθ+D. Vanishing of the top two coefficients of θ⁶ gives

    C=−A³−2AB,   D=A⁴+A²B−B².

Indeed, the θ³ coefficient before substitution is A³+2AB+C and the θ² coefficient is A²B+B²+AC+D. If A=0, then θ⁴=Bθ²−B² implies θ⁶=−B³ and the projective points at exponents zero and six coincide. Thus A≠0. Normalize u=θ/A, z=B/A². The governing relation becomes

    u⁴ = u³+zu²−(1+2z)u + 1+z−z²,
    u⁶ = −z(2+3z)u + (1+z)(1+z−z²).

The constant 1+z−z² cannot vanish since u has degree four. Moreover z,1+z and 2+3z cannot vanish because exponents 0,1,6 are projectively distinct. These four polynomials may therefore be divided out before forming resultants.

Starting with the coordinate vector of 1, multiply by u repeatedly in the displayed quotient. For each candidate exponent n≤125 require the final two coordinates to vanish. Every B₃-compatible fourth exponent r≤64 has a nonzero resultant; thus in characteristic zero the row cannot reach its fourth term. For any fifth exponent s≤125 the characteristic must divide the gcd of the integer resultants at r and s.

The script `verify_singer_uniform_016.mjs` evaluates all B₃-compatible pairs, including all four coefficient polynomials at every retained prime. It finds 1,172 pairs with nontrivial resultant gcd, 245 distinct gcds, 26 possible prime divisors and 1,655 modular simultaneous tests. Their nontrivial common irreducible factors give 21 parameter polynomials. There is no pair on which all four polynomials vanish identically in the candidate characteristic, so a transcendental z cannot supply five terms either.

For an algebraic parameter, the degree-four basis remains independent over the smaller field Fp(z). Consequently a power belongs to the line or is scalar over k precisely when it does so over Fp(z), as in `QuarticLinesOverArbitraryFields.md`. Construct the quartic over that finite field, test irreducibility by Frobenius, and enumerate increasing exponents up through the next required deadline or the first projective return. Just two of the 21 quartics are irreducible. The F5 parameter has minimal polynomial Z+3, and has the row and period 39 stated above. The F7 parameter has minimal polynomial Z+6, and has the row and period 80 stated above. Each completes its projective cycle before it can supply a fifth distinct point under the deadline.

The JSON `singer-uniform-016.json` records the tested parameter polynomials, trace endpoints, resultants, and recursively checkable primality witnesses. This is an exact integer computation and an algebraic proof; its full Lean formalization is pending.
