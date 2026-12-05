# Four-uniform powers with ground exponent five and a small unit-circle exponent

Let m≥2 be even, q=2^m, K=GF(q), L=GF(q²). Write b for the exponent on K* and r for the exponent on the subgroup of order q+1. We use b=5. The CRT determines the power on L uniquely. The following classification holds for every positive odd r≤511, and equally for −r since the q-power Frobenius acts trivially on K and negates the unit-circle exponent.

* At m=2 the four-uniform permutations are precisely r≡1 or −1 modulo 5.
* At m=6 they are precisely r≡4 or −4 modulo 65. The corresponding exponents modulo 4095 are 2084 and 2336. Each has maximum four in a complete original-field scan.
* At every other positive even m there are none.

The same list transports under simultaneous compositional inversion of the residues. In particular at every even m≥10 the ground-five class and its reciprocal have no four-uniform lift with an odd unit-circle representative through 511. There is also a growing range with no fixed upper limit: for m≡2 modulo four, m≥6, no such permutation has positive odd r≤√q/3. The effective range below can be larger.

## A character test and explicit Weil bound

If 4 divides m, then 5 divides q−1. Otherwise m≡2 modulo four. The derivative of the ground map x↦x⁵ is 1+x⁴+x. Its fibres have four elements whenever T(y)=1, where T is the relative trace K→GF(4). This follows from the four-element kernel of x↦x⁴+x, equality of kernel and trace-image dimensions in the usual additive Hilbert 90 identity, and T(1)=1.

Define H₀=0, H₁=1 and Hᵢ₊₂=Hᵢ₊₁+zHᵢ. For the two roots x,x+1 of X²+X=z, induction gives Hᵣ(z)=xʳ+(x+1)ʳ. When the absolute trace of z is one these roots lie outside K, their K-conjugates are each other's increment partners, and both norms equal z. Put F(z)=z^((5−r)/2)Hᵣ(z). Writing d=r+h(q+1), 2h≡5−r modulo q−1, shows that the actual derivative at either root is precisely F(z). Consequently a single nonzero z with absolute trace one and T(F(z))=1 yields six original inputs.

There are eight additive characters for these three binary conditions, indexed by ε∈GF(2), λ∈GF(4). Their phases on K* are εz+λF(z). Their signs are (−1)^(ε+Tr₄/₂(λ)). In every phase replace cz^(2i) by √c z^i until each nonconstant monomial has odd exponent. This preserves absolute trace for positive and negative i. Coefficients lie in GF(4), so √c=c². A leftover constant c contributes the sign (−1)^Tr₄/₂(c), since m/2 is odd. This computation is finite and independent of m.

Let A be the sum of signs of the constant phases after reduction. For each nonconstant phase, record its nonzero pole orders among zero and infinity. With t poles of odd orders eᵢ the connected Artin–Schreier curve has 2g=Σ(eᵢ+1)−2. The Hasse–Weil point-count estimate bounds the sum of its additive character over K* by 2g√q+(2−t), since at most 2−t regular endpoints have been omitted. Put B=Σ2g and E=Σ(2−t) over nonconstant phases. For the number N of successful parameters we obtain
```
8N ≥ A(q−1) − B√q − E.
```
The standard ingredients are the Artin–Schreier genus formula (Stichtenoth, *Algebraic Function Fields and Codes*, Proposition III.7.8) and the Hasse–Weil bound for smooth projective curves. Each reduced phase with an odd-order pole is geometrically nontrivial.

For every odd r≥11, write k=(r−5)/2≥3. The constant and linear coefficients of Hᵣ are one: Hᵣ(0)=1 and Hᵣ=H_((r−1)/2)²+zHᵣ₋₂. Its degree is (r−1)/2, by the same recurrence or the power-sum identity. If k is odd the pole of order k at zero survives for every λ≠0. If k is even, k≥4 and the term of odd pole order k−1 survives since its double exceeds k. Thus only the trivial phase is constant and A=1. The largest exponent of F is two. Its reduced pole order at infinity is at most one. Each of the six phases with λ≠0 therefore costs at most k+1 in B, the remaining εz phase has genus zero, and E≤7. This proves
```
8N ≥ q−8−(3r−9)√q.
```
It is positive whenever r≤√q/3. For r=7 the exact pencil gives A=1, B=10, E=2, already sufficient whenever r≤√q/3. For r=3 the full exponent is q+4. Its derivative has kernel of size 2^gcd(m−2,2m)=16. For r=5 the unit-circle restriction is noninvertible. For r=1 the classified antipodal family excludes four-uniformity at m≥6 (600cca438ae0db02c08c538d48a7e0c02d306929). For r=9 the independent two-norm construction gives at least eight at m≥6 (497ed22e102e506e4328b856995b6c26699fffed).

## Checking the finite range

For odd r≤511 the exact character ranks satisfy B≤1522 and E≤6. The only r with A=0 are 1,5,9 and were handled above. Thus q−1−1522√q−6>0 as soon as m≥22. At m=6,10,14,18 direct trace tests give respectively 166,198,194,180 successful unit representatives in the list of odd integers from 1 to 511 (integers can reduce to the same residue). Every one of these 738 rows contains six original inputs, with all 4,428 derivative values checked by tower multiplication. In half-degrees 10,14,18 the only unit cases left by this first test are 1 and 9. At m=6 the surviving residue classes after that test are 1,4,9,56,61,64 modulo 65. Full enumeration at those six exponents gives maxima 8,4,12,12,4,8 respectively. Direct enumeration in the 16-element field gives the m=2 line.

`node check.mjs` rebuilds the certificate with no external library. The physical CSV columns are half-degree, field polynomial, quadratic constant, positive odd torus representative, ambient exponent, trace-one norm, common output, then six distinct packed inputs. A packed integer a+qb denotes a+bω, with ω²+ω equal to the indicated quadratic constant. The complete all-target maxima for the residuals use the single polynomial bases listed in small-fields.json.
