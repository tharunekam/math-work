# Two more complete fibers of the resonant family

For the two h=3 specializations below, the table lists every positive integer x for which (1+ax)(1+bx)(1+cx) is a square.

| T | (a,b,c) | All positive x |
|---:|---|---|
| 62 | (427,759,35409105994) | 9, 27312, 109256, 20394152369760 |
| 100 | (1111,1975,623949824086) | 9, 71088, 284360, 359384989604448 |

Run `node verify-complete-specializations.mjs` in this directory. The optional argument 62 or 100 selects one fiber. Output includes square roots of the original products, local and periodic exclusions, and the final exponent bounds.

## Square classes and congruence lines

The previously checked genericCover routine supplies all positive square classes of the three linear factors and independently settles its two short-period cases on each fiber. On each of the two remaining classes write D for the squarefree field of the first pair, K=b−a, and H=2abx+a+b. There is a nonnegative integer V with H²−D V²=K². The case V=0 has H=K and cannot give a positive x. For g=gcd(H,V), let m=(K/g)² and z=(H/g)/(V/g) modulo m. The denominator is a unit modulo m and z²≡D modulo m. Each admissible pair (m,z) is included by the established congruenceLines routine.

One remaining class contains no positive input. We use the finite periodic continued-fraction certificate of SixCompleteFibers.md: for each line it enumerates all norm anchors in one complete period of the signed continued-fraction state and filters all powers of its return matrix by modular square tests. Any positive norm solution yields a convergent by Legendre's criterion as in ResonantSpecializedFibers.md. Vanishing of all residue classes for all anchors therefore proves the exclusion, with no height bound. Each use here checks the routine's initial-state hypotheses.

The other remaining class contains the displayed regular input x₀, respectively 109256 and 284360. First reduce the lines by elementary necessary conditions at primes p dividing K. If e is the exponent of p in K, enumerate x modulo p^{2e+2}, or p^{2e} where the former range exceeds the stated computation limit. A modulus larger than the limit may be omitted; an omitted test cannot remove a line. Let u denote the p-part of g, compute H from x modulo that modulus, and enumerate both signs and all lifts of V from its quadratic residue. Only primes not dividing D are used. Require that all three prescribed square-class multiples are squares modulo the modulus, that H and V are both divisible by u but not both divisible by pu, and that H−zV is divisible by p^{2e}/u. These necessary conditions preserve every solution and leave four lines in each case. Two are not the lines of the regular input or its conjugate; the same periodic certificate eliminates every exponent on each.

## The marked conjugate pair

If (H₀,V₀) and (H,V) belong to the same line, put H'=H/g and similarly for the other three coordinates. The quotient of H'+V'√D by H₀'+V₀'√D has coefficients

$$
 (H'H₀'−DV'V₀')/m,\qquad (V'H₀'−H'V₀')/m.
$$

Both are integers because the two primitive numerators reduce to z times their denominators and z²≡D mod m. The quotient has norm one. For the opposite line replace V₀ by −V₀. Thus every positive solution remaining is in one of the two signed orbits of this one small marked point under the least positive integral norm-one unit ε>1. The marked coordinates are (70818210802,6) at T=62 and (1247899645086,210) at T=100.

The respective periods of √D are 141354890 and 145282128. The verifier independently follows the positive-denominator recurrence to its first return Q=1. Both periods are even, so the first norm-one unit is the convergent just before the last partial quotient 2⌊√D⌋. It need not be written as an enormous integer. Write the period length as 2r. The digits after the initial integer and before the last digit form a palindrome. With the usual symmetric continuant matrices A(t)=[[t,1],[1,0]] and B=A(a₁)…A(a_{r−1}), the needed first column is that of A(⌊√D⌋)B A(aᵣ) Bᵀ. Multiplying modulo a product of chosen odd primes yields simultaneously the exact unit at all of them. Products are accumulated in small exact blocks, with arbitrary-precision modular matrix products for the larger merges. For the positive quotient recurrence, the update Qnext=Qprev+a(P−Pnext) equals (D−Pnext²)/Q. The quotient, its product with Q, and all integer update operands are exactly representable in the verified ranges. The product a(P−Pnext)=Qnext−Qprev is bounded by the conventional complete-denominator bounds.

Put S₊=H₀+V₀√D and S₋=H₀−V₀√D=K²/S₊. Here K≤S₊<Kε: the least convergent numerator of this many positive digits grows at least by a factor two every two digits, dwarfing 2H₀. Thus the first positive representatives of these two orbits in [K,Kε) are S₊ and εS₋. Any solution with H+V√D≥K has a nonnegative exponent from S₊, or a positive exponent from S₋. The explicit first-field exponent bound in SingleOrbitExponentBound.md applies to those normalized representatives, with the appropriate second pair field retained. We add two to its strict bound to accommodate the offset by one. No exponent is discarded using an unproved estimate of the regulator.

The modular sieve progressively lifts nonnegative exponent residues modulo lcm(1,…,j). Each finite-field index test is applied only when its period divides the current modulus. Once the modulus exceeds the rigorous exponent bound, each survivor is a single integer; remaining prime tests can then be applied directly. The flows starting at both S₊ and S₋ retain only index zero. The latter is harmless because its conjugate has the same H-coordinate. The cutoffs are passed at stages 443 and 463 respectively. This proves that the regular input is the only additional positive input in either fiber.

The original W122 family, square-class enumeration, balanced Pell equations and explicit exponent bound are reused here. The W100 contribution is the ramified line filter, the direct small marked representative and its conjugate, the half-period modular unit computation and these two complete specializations. The large-period exclusion of unmarked lines uses the W122 modular transfer program from SixCompleteFibers.md. The two results concern these precise integer triples.

