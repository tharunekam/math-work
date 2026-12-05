# An exact binary-polynomial criterion for the remaining exclusion step

Let q=2ⁿ with n>0, let d>0, and put V=X^q−X and D=(X+1)^d+X^d in GF(2)[X]. For a monic irreducible h over GF(2) dividing V, write r=deg h and set

    m_h = deg gcd(V, h∘D) / r.

For every b∈GF(q) with binary minimal polynomial h, m_h is exactly the number of x∈GF(q) satisfying D(x)=b. In particular the quotient is an integer. This requires no permutation or parity assumption on d. The formula works for any polynomial D over any finite ground field in a finite normal separable extension.

## Proof

The polynomial V has the q elements of GF(q) as its simple roots. Consequently the degree of gcd(V,h∘D) equals the number of x for which h(D(x))=0. These are exactly the inputs whose output is a root of h. There are r such output values in GF(q). They are conjugate under the Galois group. Every automorphism sends inputs above one chosen output bijectively to inputs above its conjugate, because D has coefficients in the ground field. Their fibres therefore all have the same size. Dividing the total number of inputs by r proves the formula.

Every output's minimal polynomial is monic, irreducible and divides V. Every monic irreducible divisor of V is the minimal polynomial of some output-field element, including elements outside the image of D. Those polynomials simply give m_h=0. For any nonzero increment a of the power map, the change of variables x=ay scales the output by a^d and leaves fibre cardinalities unchanged. Thus the canonical differential uniformity is at most B if and only if

    deg gcd(V,h∘D) ≤ B deg h  for every monic irreducible h dividing V.

All polynomial arithmetic in this display occurs in GF(2)[X]. W23's earlier FiberGcdUniformity.lean instead forms a separate gcd over GF(q) at each output b. Its normalization and the Mathlib minimal-polynomial class results are the dependencies for this formulation.

The trace-zero pair-centre refinement gives the corresponding half-sized identity. Replace V by T=Σ_{i<n}Y^(2^i), replace D by the Dickson pair polynomial P_d, and multiply the quotient by 2 to recover the derivative-fibre cardinality. This follows because T is the separable vanishing polynomial for the centres, the map x↦x²+x has fibre size two there, and conjugation preserves T and P_d.

## The open condition

Fix the same candidate exponent, modulus, orbit and explicit standard-family sets as in parent reduction R1.H4. It is sufficient and necessary to establish the following purely arithmetic implication for the nonstandard eligible candidates. If some monic irreducible h dividing V has deg gcd(V,h∘D)>3 deg h, then some monic irreducible k dividing V has deg gcd(V,k∘D)>4 deg k. For monomial derivatives in characteristic two every nonempty fibre is even, so the latter strict inequality produces at least six input points. This formulation retains the original four-attainment premise exactly. W23 also proved the universal even-dimensional unit lower bound in EvenFloor.lean.

The conditional has not been proved for every n,d. The 19 extra compatible examples in ORBIT-OBSTRUCTIONS.md give examples beyond the fixed output 1. The dedicated verification script checked the exact binary-polynomial gcd degrees against the independent full-orbit spectrum for 2,849 triples (n,d,h).

## Formal files

OrbitWeights.lean proves the abstract count by complete Frobenius orbits. SplitEliminant.lean proves that, on any finite parameter set over any finite field, the actual Sylvester resultant divides the B-th power of the field vanishing polynomial exactly when all projection fibres are bounded by B. DifferentialResultant.lean specializes this to W23's Dickson pair centres. MinpolyWeights.lean transports fibres by field automorphisms and gives the degree ratio for one irreducible source. GcdFibres.lean assembles the gcd identity for arbitrary polynomial maps. CanonicalGcd.lean specializes the resulting all-irreducibles bound to the upstream diffUnif definition. Hosted diagnostic receipts determine which files have completed kernel checking.

The locally staged two-step descendant under nested/ separates the algebraic bridge from the remaining binary-polynomial exclusion. The candidate positive child combines the research lemmas with the previously accepted derivative-moment proof. The frozen parent and its three accepted positive children are unchanged.

## Exact periods at the two non-rational outputs in GF(4)

For any odd fixed d, factor h(D) with h=X²+X+1, counting its distinct factors by degree. If c_s is the number of distinct degree-s factors, each non-rational element of GF(4) has exactly (Σ_{s|n} s c_s)/2 normalized preimages at even degree n. This is the binary gcd formula with deg h=2, and repeated factors contribute only once. A degree n is obstructed precisely when that sum exceeds eight. The following entries are divisibility-minimal even permutation degrees covering every such obstruction, for the 20 powers previously blind at output 1. A union of divisibility conditions is always intersected with gcd(d,2^n−1)=1.

| Exponent | Divisibility-minimal degrees for a defect at either conjugate output |
| --- | --- |
| 5 | None |
| 7 | 8 |
| 13 | 20 |
| 73 | 8, 84 |
| 115 | 14 |
| 119 | None |
| 145 | 50 |
| 175 | None |
| 187 | None |
| 215 | None |
| 245 | 34 |
| 325 | None |
| 329 | 8, 250 |
| 371 | 20, 44, 334 |
| 455 | 26 |
| 545 | 162 |
| 595 | None |
| 665 | 538 |
| 805 | 62 |
| 847 | 8 |

For example d=665 has a defect over a non-rational GF(4) output exactly at the eligible multiples of 538, though a degree-14 output already gives a defect at n=14. For d=187 these two outputs and the output 1 all miss every permutation-degree defect, while the degree-four output polynomial 0x1f supplies a six-point witness at degree 12. Thus higher-degree h is essential for these elementary candidate tests.

The pure-Python gf4-output-periods.py computes the full distinct-degree factorization, proves exhaustiveness of the minimal-divisor test by enumerating subsets of the small-degree contributions, and cross-checks the two output fibres against the separately computed orbit spectrum in eligible even degrees through 12. Full degree multiplicities and periods are recorded in gf4-output-periods.json.

## Least possible output degree, across all even permutation extensions

The two fixed-output tests leave seven powers without a witness over GF(4). One is the Gold exponent 5. For each other power we tested all smaller possible degrees of irreducible output polynomial before taking the first witness. The smallest possible output degree is three for 187, 215 and 325, four for 119, and five for 175 and 595.

Thus among the 340 odd d from 5 through 1023 with 3∤d, precisely one (d=5) is four-uniform in every even permutation extension. For the 339 others the smallest output degrees of obstruction have counts 320, 13, 3, 1 and 2 at degrees one, two, three, four and five. The maxima five really are necessary across all eligible extensions, not just short computations. Every witness persists in infinitely many even permutation degrees for the same exponent.

The same classification applies to all positive exponents whose odd part is at most 1023 and is coprime to 3. Writing d=2^j e, one has D_d(x)=D_e(x)^(2^j), so the change sends each output to a conjugate with the same binary minimal polynomial and preserves every fibre size. Powers of two themselves have constant normalized derivative 1. Within 1≤d≤1023, 682 exponents are eligible in some even degree, of which exactly the eight values 5·2^j≤1023 keep uniformity four at every eligible even degree. The remaining 674 have an obstruction in infinitely many eligible even degrees. The 341 multiples of three have no even permutation degree.

For fixed h of degree r we computed the distinct irreducible input factor-degree counts c_s of h(D), necessarily with r|s. A witness exists in an even permutation degree n precisely when Σ_{s|n} s c_s>4r. For a degree s with s c_s>4r it suffices to test lcm(2,s) for compatibility. Otherwise s≤4r, leaving at most the four possibilities r,2r,3r,4r, and all subset least common multiples can be tested. This gives a finite and exact procedure over every possible extension degree. Multiple factors of the same degree contribute together.

min-output-degree.py, min-output-degree.json and verify-output-minima.py contain the calculation, per-exponent witness and a separate check. The independent verification replaces distinct-degree factorization by direct Frobenius gcds up to max(2 deg(h∘D),12r) on the negative cases. If an obstruction existed it would appear below that bound by the preceding least common multiple argument. At d=665 the degree-538 case has exactly 538 normalized derivative inputs above either nonrational element of GF(4), since h(D) has two distinct irreducible factors of degree 538 and every smaller input-factor degree is incompatible with n=538.
