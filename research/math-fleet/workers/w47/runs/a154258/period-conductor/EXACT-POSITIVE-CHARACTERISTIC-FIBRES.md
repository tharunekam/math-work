# Exact positive-characteristic exceptions to the four-hit bound

Fix an odd prime q≥7. For an odd prime p with q dividing the full Fibonacci state period T_p, put d=T_p/q. In each pair of residue classes s mod d and t mod d, consider the q² pairs of Fibonacci indices modulo T_p. For each fixed parity of s, measure the maximum multiplicity of a residue F_s+F_t² mod p, allowing the two classes and the residue to vary. The programs below determine exactly which eligible p have maximum above four and the actual maximum for each such p. All remaining p have maximum at most four. This gives an upper bound on each actual top-layer contribution to a minimal full-progression cover. Any further admissibility conditions on the index pair only reduce its contribution.

## Why four input rows suffice in finite characteristic

Write α²=α+1, β=−α⁻¹, w=α−β, w²=5. For fixed base indices, translate the two μ_q cosets to μ_q². The hit equation has form

    aX+bX⁻¹+cY+dY⁻¹+e=0,    ab/(cd)=−5(−1)^s.

The four nonconstant coefficients are nonzero and ab differs from cd when p≥7. As in TWO-INDEX-PERIOD-CONDUCTOR.md, matching the units of the quadratic Laurent equation proves geometric irreducibility for every constant term, including singular offsets. On the normalization of the curve, X, X⁻¹, Y and Y⁻¹ have at most a simple pole at any of the four smooth corners of its closure in P¹×P¹, and no other poles.

If at least five distinct torus points are hits, their evaluation rows [1,X,X⁻¹,Y,Y⁻¹] span a space of dimension four. The actual coefficient vector bounds their rank above by four. Rank at most three would provide a second linearly independent Laurent equation G of the same support at all the points. It induces a nonzero rational function on the irreducible curve: divisibility by the original equation in the Laurent polynomial ring would force a scalar multiple, since the Newton polytope of a product is the Minkowski sum and G has support in the same diamond. The four corners bound its pole divisor by four. Each affine hit has a preimage on the normalization, yielding five distinct zeros, a contradiction. This proof applies directly over the algebraic closure of the finite field.

Choose four independent rows. Their five signed maximal minors U_0,...,U_4 give their unique coefficient vector up to scale. In particular U_1,...,U_4 are all nonzero and

    U_1 U_2 − h U_3 U_4 = 0,    h=−5 or 5.

All coordinates are powers of the same primitive q-th root. In Q(ζ_q) we evaluate the corresponding signed minors at exactly the same exponents. An identically zero nonconstant cofactor over this cyclotomic field stays zero in every characteristic p≠q, so such a tuple is discarded. For every remaining tuple and both signs the program checks that the real cyclotomic norm of the displayed obstruction is a nonzero integer. A finite characteristic admitting that pivot must divide this integer. This exhaustive computation for the specified q can run independently of the earlier uniform characteristic-zero classification.

## Complete enumeration and exact norms

Translate one input point to the origin. Enumerate every three-element subset of the other q²−1 pairs, modulo translations using each of the four origins, simultaneous nonzero scalar multiplication in both coordinates, and optional inversion in the Y coordinate. Translating the exponents multiplies X and Y by q-th roots; these are shifts inside their allowed physical cosets. Simultaneous scaling changes the primitive root used to index the grid. Inverting Y exchanges the sign of its unrestricted base index. All operations preserve the designated parity of s. The full range of primitive roots is inspected explicitly when fixing the physical Fibonacci phases.

Three points on a vertical, horizontal, or slope ±1 diagonal line cannot be hits. In the diagonal case, substitution Y=γX or Y=γ/X gives a Laurent polynomial supported at exponents −1,0,1. Identical vanishing would force ab=cd. The row and column cases follow directly from the same quadratic degree bound.

The program expands each signed minor by its 24 permutation terms in Z[T]/(T^q−1). A cyclic coefficient vector evaluates to zero at ζ_q exactly when all its entries are equal. Complex conjugation exchanges the two X columns and the two Y columns and fixes each opposite cofactor product, so both signed obstructions are real. Put Z=ζ_q+ζ_q⁻¹ and write C_i(Z)=ζ_q^i+ζ_q^(−i), using C_0=2, C_1=Z and C_i=Z C_{i−1}−C_{i−2}. The real minimal polynomial is 1+Σ_{i=1}^{(q−1)/2} C_i. The program evaluates the obstruction in this quotient and computes the absolute determinant of its integral multiplication matrix by fraction-free elimination. For each nonzero norm it verifies integer reconstruction from the factors. Every factor used as a prime is certified recursively by the complete factorization of p−1, Fermat's equality, and a gcd witness for each distinct prime dividing p−1 (Lucas's primality criterion).

## Exact Fibonacci phases without discrete logarithms

In characteristic p≥7 work in the two-dimensional algebra B=F_p[α]/(α²−α−1). It is a field when 5 is a nonsquare and a product of two copies of F_p when 5 is a square. The involution sends α to β=1−α. Its norm-one group is cyclic in either case; in the split case it consists of pairs (u,u⁻¹). The order of α divides N=p−1 in the split case and N=2(p+1) in the nonsplit case. Removing all q-factors from N and then taking powers of q obtains a primitive q-th root from α whenever q divides its order. For odd q this condition is equivalent to q dividing T_p. Each such root belongs to the norm-one group because its order is odd and α has norm −1.

For each primitive root ξ, evaluate the four pivot rows and their five signed minors in B. The chosen cyclic involution ξ↦ξ⁻¹ exchanges U_1 with U_2 and U_3 with U_4 and fixes U_0. The two products are therefore scalars; require their nonvanishing and their exact ratio h. For the actual Fibonacci phases write b=0 for h=−5 and b=1 for h=5. There must be a common scalar λ∈F_p^× for which

    U_1=λ w α^s,   U_2=−λ w(−1)^s α^(−s),
    U_3=λ α^(2t),  U_4=λ α^(−2t),   s≡b mod 2.

Consequently λ²=U_3 U_4. Conversely test both scalar square roots when they exist; for each require U_3/λ and U_1/(λwα^b) to belong to ⟨α²⟩. These elements have norm one by the designated ratio and the norm of wα^b. In the cyclic norm-one group, membership in ⟨α²⟩ is equivalent to annihilation by the exact order of α². The program computes that order from N and the certified factorization of N. These two independent membership tests supply suitable integer s and t. The remaining coefficient U_0 is scalar, and the shift residue is free in F_p, so it gives no further restriction. Thus this is also sufficient. The optional all-phases mode omits only this membership restriction and gives the corresponding enlarged torus bound.

Finally, the two opposite-coordinate sums are scalar on every ξ^i. Tabulate these sums independently and convolve their multiplicity histograms at the required offset. Each recorded pivot reproduces at least its four starting hits. The output retains the maximum over every pivot, primitive-root embedding, and allowable sign for λ. An independent checker builds the ordinary Fibonacci recurrence for every tested small prime, enumerates every pair of period cosets and every residue, and compares without any cyclotomic or curve calculation.

## Consequence for finite progression covers

Let e=v_q(D)>0 for the joint period D of an inclusion-minimal full cover, and fix an admissible base pair avoiding the primes with smaller q-valuation. Vary both indices in steps of D/q as in the conductor paper. Every active prime has v_q(T_p)=e and contributes at most its tabulated capacity for the common parity of the first index (or four if absent from the list). Hence q² cannot exceed the sum of the capacities of the distinct active primes. Extra sample points or primes outside the actual top layer do not enter this conclusion.
