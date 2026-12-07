# A reflected Binet intersection excludes both input parities

Let T_p be the exact Fibonacci state period modulo p, and let d_p=T_p/gcd(T_p,6). A regular characteristic has normalized period 1, a power of two, an odd prime power, or twice an odd prime power. Allow any finite set of regular prime characteristics, and give each one a single arbitrary forbidden residue for the shift F_s+F_t². Add the two exceptional primes 41 and 107 with arbitrary residues. For **either input parity**, every further prime p with 15 dividing d_p still leaves an admissible shift outside all forbidden residues. All the chosen indices can be greater than one. There is no restriction on the size of p or on the other prime divisors or exponents of its period.

The theorem also excludes every p with v₃(d_p)≥2 or v₅(d_p)≥2, even without 15 dividing d_p. Together with the earlier 2,3,5-support theorem for a three-exception cover, this restricts a putative third genuine exception accompanying 41 and 107 to d_p=2^a·3 or 2^a·5 with a≥2. The conclusion is about a modular obstruction for A154258. The universal pointwise assertion that the additive prime exists remains open.

## The involution

Work over the algebraic closure of the characteristic-p field. The nonexceptional small characteristics 2,3,5 cannot have 15 dividing d_p. Take a root α of x²−x−1 and write the other root as −α⁻¹. For even indices, scaling the forbidden shift equation by a nonzero factor and absorbing the constant of the square gives

    A X + B/X + C Y + D/Y = c,   X=α^s,   Y=α^(2t),

where B/A=−1, D/C=1 and AB/(CD)=−5. For fixed remaining primary coordinates, let (U₁,V₁),(U₂,V₂) be the non-quinary multipliers of two selected ternary lifts. Thus the common unknowns (x,y) range over a product of groups of 5-power order. The two forbidden equations substitute X=Uᵢx, Y=Vᵢy. Different ternary first-digit pairs give distinct translates and their ratios in both coordinates have 3-power order. Two such curves have at most four common geometric torus points, including singular cases. Indeed, if V₁=V₂, subtract the two equations and solve first for x with at most two choices, then for y with at most two. Otherwise V₁/V₂ is different from ±1. Elimination determines y and 1/y as Laurent polynomials in x of exponents between −1 and 1. Their product equals one on at most four points. Identical equality would give a rational root of the irreducible first equation. The discriminant proof of irreducibility for every c and p≥7 is in stripe-verification/MIXED-THIRD-CHARACTERISTIC.md at 01a4c867fec0239c7a3cb37cf717e70d10dc960d.

The following involution swaps the two equations and hence preserves their entire intersection:

    ρ(x,y) = ( B/(A U₁ U₂ x),  D/(C V₁ V₂ y) ).

For example A U₁ times the reflected first coordinate equals B/(U₂ x); each of the other three terms likewise becomes the corresponding term of the second equation. The signs have trivial 3-primary component. If ρ took even one point of the product of quinary subgroups into that product, the 3-primary components of U₁U₂ and V₁V₂ would both be one. The Fibonacci state has T_p=lcm(ord α,ord(−α⁻¹)); hence ord α has the same 3-adic valuation as T_p. For the two indices sᵢ=2h+12iᵢ, tᵢ=2g+12jᵢ, the two conditions imply

    s₁+s₂ ≡ 4h ≡ 0 (mod 3),       2(t₁+t₂) ≡ 8g ≡ 0 (mod 3).

Every admissible phase used here has h or g nonzero mod 3. Consequently ρ sends all quinary intersection points into the complementary part of the intersection. It is injective and the full intersection has at most four points. At most **two** quinary points can lie on both translates. It therefore suffices to find two surviving ternary first-digit pairs outside the 107 stripe and three surviving quinary first-digit pairs outside the 41 stripe on one surviving binary label. Distinct first-digit pairs still give distinct torus points at all allowed higher powers. CRT lifts the independent primary choices. Unconstrained higher odd coordinates may be chosen from their regular survivors in this same phase.

## Independent numerical certificate of the two and three projections

In each phase s=2h+12i,t=2g+12j, fix i,j modulo 2 as a binary label. There are 64 labels per input parity. In the 14-field ternary prefix on the 81² grid fix the two lowest residue choices modulo 17,19. Compute the exact first-digit allowed mask and charge each remaining field its largest fiber on the surviving grid. Use the better of this floor and the previously proved whole-phase floor. There are 11,628 cases. For each prefix floor L, the regular ternary survivor measure is at least

    941318067742583150103 / 2^72 + (L−2681)/6561.

The previous numerator was 790803208866154725797. In the old T=8748 layer, 22 unknown characteristics were charged 6855317350422168319 units of 2⁻⁷² each. The completed primitive factorization at a0c508290abdfe9c2961bb63acf9a83bb30c7f6d replaces those 22 terms by three actual primes. On each of the 36 phases, the 20-bit histograms of the actual reduced shifts have maxima at most 12,12,10 per 729² points respectively. Rounding each deletion separately upwards gives the displayed numerator. The complete factorizations, Pocklington terminals and elliptic-curve certificate replays are fixed at that commit in third-largest/joint-census/residue-covers/odd-prime-powers-ternary/. The two already-identified T=8748 characteristics retain their earlier charges. The full finite-factor and CRT reduction is independent of any unproved primality hypothesis.

For quinary digits use the earlier per-phase lower bounds indexed by n modulo 55. Remove only stripe cells which are consistent with the two actual residues modulo 5 and 11. For ternary digits use the similarly conditioned 17,19 mask. A binary label is certified good when subtracting the number of possible stripe digits from the two support lower bounds leaves at least two and three respectively. There are 37,642,631,565 combinations per parity of residues modulo 3,7,23,17,19,107,41,5,11. Distinct masks are counted with exact multiplicities.

| Input parity | Ternary masks | Quinary masks | Combined masks | Certified by full-signature test | Certified after restricted eight-field test | Final binary mask/signature pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Even | 30 | 17 | 404 | 37,642,627,859 | 37,642,630,915 | 14 |
| Odd | 5 | 13 | 43 | 37,642,631,005 | 37,642,631,405 | 4 |

The full-signature test bounds the mass of every discarded binary label using only the fixed residues at 3,7,23, then compares it with the proved survivor mass at that actual signature. The second test computes the eight-field floor restricted to good labels. Absolute tail bounds from dyadic-tail-repair/ at cb19fbf830e6170b2a7f24a9438c91d439b77bfb guarantee positive surviving mass at 584/4096 even or 580/4096 odd. In the final 18 cases calculate the 21-field prefix floor directly on the good labels, retaining the same three fixed residues. The even floors range from 30644 to 34152 and the odd floors from 32608 to 32816; the strict positivity thresholds are 28434 and 28437. Only the sums of individual largest losses are needed in these 18 cases. Native C/C++ and independent JavaScript implementations yield the same counts, mask/signature pairs, weights, and all these integer floors.

## Higher primary powers and the modulus of an arithmetic progression

Let S denote a proven lower measure of survivors in a q-primary phase. If a stripe covers at most c compatible first-digit cells, then the surviving fraction outside that stripe is at least S−c/q². From ceil(9S₃)−c≥2 and ceil(25S₅)−c≥3 it follows that the ternary and quinary surviving fractions on the successful binary label are strictly greater than 1/9 and 2/25, respectively.

If 25 divides d_p, fix all coordinates other than its quinary coordinates. On a quinary subgroup of ordinary order Q≥25 each ordinary Fibonacci value occurs at most twice, by the quadratic Binet equation, hence the forbidden fiber occupies at most 2/Q≤2/25. If 9 divides d_p, let the ternary order be Q≥9. For two different ternary first-coordinate values to have the same ordinary Fibonacci trace, their product must be −1, forcing h≡0 modulo 3 as above. For two different ternary second-coordinate values to have equal squared Fibonacci values, their product in the Y-coordinate is one, forcing g≡0 modulo 3. Thus at least one trace is injective in every eligible phase, and the conditional forbidden fiber has fraction at most 1/Q≤1/9. The other stripe and regular coordinates can be fixed independently in each application.

In particular, if all odd primes dividing the modulus of an arithmetic progression are regular apart from 41,107 and one p of the excluded kinds, that progression contains infinitely many actual prime-plus-Fibonacci-plus-squared-Fibonacci integers. Choose an admissible escaping shift against the progression residue at each odd prime, with parity such that the residual is odd when the modulus is even. Its required residual prime then lies in a reduced residue class; Dirichlet's theorem applies. This consequence gives infinitely many represented integers in each such progression.

## Reproduction

Run `node --max-old-space-size=160 check-reflected.mjs` after unpacking the adjacent replay archive. It reads the two inherited primitive-number receipts and the two small numerical bounds, recomputes the residue histograms, creates every conditional ternary grid, evaluates the weighted CRT census, and checks every remaining binary prefix. A separate native implementation, its 18 final rows, its compressed-count output, provenance and the earlier ten-checksum regeneration receipt are included. Reflection.lean is a stock Lean 4.33.1 proof of the reflection counting and the phase congruence. The plane-curve argument, absolute tail bounds and finite searches are mathematical and computational certificates.
