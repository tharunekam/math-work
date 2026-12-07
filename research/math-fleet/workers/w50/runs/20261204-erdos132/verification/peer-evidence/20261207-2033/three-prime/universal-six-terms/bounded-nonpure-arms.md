# Every genuinely nonpure first arm and ordered mirror comparison has bounded conductor

This concerns finite groups of rotations in the Euclidean plane in the W50 asymmetric marked-length argument. The group can have arbitrarily many prime factors. Let P=2·3·5·7·11·13·17=510510.

**First arm.** Normalize an acute marked triple to 1,b,c and a further site from the first neighbor to 1−q. Set U=1−q−b and V=1−q−c. If U and V both have non-torsion doubled direction but U·conj(V) has torsion doubled direction, there exists one integer d in {1,…,14,16} such that the orders of b,c,q and the phase ε all divide dP. In particular every involved ray order is at most 8,168,160.

**Simultaneous mirrors.** Order three marked rays as 1,b,c, with 0<arg b<arg c<π/3. Suppose both 1 and b have a mirror continuation using one of the other two rays as target. The differences U,V from the two new sites to their respective remaining rays must have a common doubled-direction class whenever both are nonpure. In that case there is a single d in {1,…,16,18,20} such that b,c and the comparison phase all belong to μ_(dP); the largest possible order is 10,210,200. If either of those remaining differences is pure, the earlier unrestricted six-term classification puts the whole root triple in μ₃₀: its nonmirror pure exception fixes both the other root and the chosen mirror index relative to the pin in μ₃₀. A second genuine mirror with the other root as target cannot be the same site, since the root rays are distinct.

These are reductions to finite charts. They do not assert that every finite exceptional chart is impossible.

## The torsion family containing any given solution

For U·conj(V)=ε·conj(U)·V, move both sides to the left and count the signed roots. There are at most eighteen terms. In any vanishing list of this length, split into minimal vanishing sublists. Within a minimal sublist the ratio of every pair has order dividing P. To see this, separate each p-primary field over the field of complementary conductor. By Φ_(pᵉ) each block of terms with the same primary exponent modulo 1/p vanishes separately: irreducibility permits only one such block. For p>18 at least one of its p slots is empty, so all slots have zero subtotal. Irreducibility then requires all terms to have the very same large-primary exponent. This elementary proof also takes care of every higher prime power. Equivalently, this is the short-relation conclusion of Mann's theorem.

Impose, for every selected sublist, every actual ratio between its monomials and its first term. All imposed constants belong to μ_P. The signed sum remains identically zero anywhere these integral character congruences hold, since one monomial factors out of each sublist. The original solution lies on a torsion translate of their connected kernel, parameterized by independent invertible variables t₁,…,tᵣ with monomial exponents and torsion coefficients. This standard parametrization follows by unimodular integer row and column operations. The free variables can be evaluated at roots of unity; the symbolic identity also holds in the complex Laurent polynomial ring.

## A Laurent factorization argument

Write star for the semilinear involution conjugating coefficients and inverting each variable. Every binomial λtᵃ−μtᵇ with torsion λ,μ has only star-reciprocal irreducible factors, up to units. Indeed write a−b as an integer multiple of a primitive exponent vector, use that monomial as one Laurent coordinate, and factor the resulting one-variable binomial by its roots of unity. A nonzero constant binomial or a monomial is already a unit.

Suppose gcd(U,V) divides a product of such nonzero binomials. This gcd is reciprocal up to a Laurent unit. Write U=gA,V=gB with A,B coprime. The phase identity and A|A*B imply A|A* by unique factorization. Applying star gives the converse divisibility, so A and A* are associates. The same holds for B, whence U* is a constant times a monomial times U and likewise for V. Applying the involution twice shows that each such constant has modulus one.

For a nonzero three-term signed root expression whose Laurent representation has at least two monomials, star-reciprocity implies purity at every torsion evaluation. Indeed some monomial coefficient is a singleton root and its reflected partner has the same modulus one. A partner consisting of one root is a root; a sum of two unit roots of modulus one is itself a root of unity, since the two summands differ in angle by 120 degrees. Thus the reciprocal multiplier has torsion constant. If cancellation in a three-term expression leaves only a singleton, that also gives purity. The only way a reciprocal three-term expression can stay nonpure at a torsion evaluation is for all its original character exponents to coincide.

For a first arm, U−V=c−b. This binomial does not vanish identically at a chart with b≠c. The Laurent argument applies. If both U and V evaluate nonpure, the occurrence of 1 in each forces b,c,q all constant on the connected family. Their nonzero values also determine the phase ε uniquely. The character congruences therefore have full rank four.

## The four ordered mirror comparisons

Use the following formulas for U,V. An elementary Laurent combination belongs to the ideal generated by the two; therefore their gcd divides the expression in the last column.

| Target at 1 | Target at b | U | V | Multiple or combination |
|---|---|---|---|---|
| b | 1 | 1−1/b−c | b−b²−c | U−V=(b−1)(b²+1)/b |
| b | c | 1−1/b−c | b−b²/c−1 | cV−bcU=b(c²−b) |
| c | 1 | 1−1/c−b | b−b²−c | cV−bcU=b−c² |
| c | c | 1−1/c−b | b−b²/c−1 | U+V=−(1+b²)/c |

Each displayed factorization is a product of nonzero reciprocal binomials and units. At a physical ordered chart b cannot equal 1 or ±i, and b=c² is impossible because the positive angles of b and c are strictly ordered below π/3. Thus none can be identically zero along the family containing that chart. The first three-term expression always contains a constant term and forces b and c to be constant whenever it remains nonpure. The nonzero comparison then fixes ε. The integral constraints have full rank three.

## Explicit denominator

Choose a full-rank subsystem of the character-difference rows. Its integer determinant has nonzero absolute value d. Applying the adjugate shows that multiplying every angle by d lands it in the group of P-th roots. The adjacent signed replay enumerates every possible support row (the difference of two monomial exponent vectors) and every full-size determinant, permitting supersets of the minimal-vanishing constraints. The first-arm support has 43 distinct nonzero rows up to sign. The ordered mirror supports have 35 each. The determinant ranges in the opening statements are the resulting exact unions.

Run `node bounded-conductors.mjs` to reproduce all five determinant spectra. The argument is a characteristic-zero mathematical reduction; no stock acceptance for the universal statement is claimed.
