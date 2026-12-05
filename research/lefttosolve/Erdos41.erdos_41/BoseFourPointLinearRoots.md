# Six explicit linear roots for the Bose four-point obstruction

The [four-point obstruction](BoseFourPointObstruction.md) excludes four distinct elements 1,t⁴,t⁵,t²³ on an affine base-field line for every degree-three element t of a field extension. Its finite-field Frobenius verification can be replaced by the following identities in integer polynomials. This version applies to arbitrary base fields and needs neither primality tests nor Frobenius calculations.

Keep the one-parameter reduction, the nonzero denominator D=1+s+s²+s³, and the three normalized minors F₀,F₁,F₂ from the original proof. Any line realization forces all three minors to vanish. The integer Bézout identity for F₀,F₂ implies

    7·13·102543251·518296420223235061 = 0

in the base field. A field has no zero divisors, so at least one displayed integer p vanishes there. This inference does not require proving any of the four integers prime.

For each p the [polynomial certificate](finite-packing/BoseFourPointLinearRoots.lean) gives integer polynomials U,V whose combination U F₀+V F₁ agrees modulo p, coefficient by coefficient, with the product of **all** parameter factors in the corresponding table rows. Thus at least one of those factors f vanishes at s. Denote the denominator-cleared cubic by M(s,T)=D T³+s(1+s+s²)T²+s²(1+s)T+s³. The table gives an explicit value g(s) for which M(s,g(s))=0 whenever p=0 and f(s)=0.

| Vanishing integer p | Factor f(S) | Base-field root g(S) |
|---|---|---|
| 7 | S+5 | 1 |
| 13 | S+6 | 1 |
| 102543251 | S+46443394 | 53258434 |
| 102543251 | S+79187456 | 28882333 |
| 102543251 | S²+79455653S+42889320 | 102543250+71051005S |
| 518296420223235061 | S+281289289506351748 | 1 |

For each row the certificate supplies an integer polynomial Q with M(S,g(S))−f(S)Q(S) divisible coefficientwise by p. In fact the Lean file checks exact integer identities by adding p times the coefficientwise quotient, so the six substitution steps are meaningful in every field of the indicated characteristic. A cubic with the base-field root g(s) cannot be the irreducible cubic of t. This finishes the universal-field exclusion without proving any of the auxiliary residue polynomials irreducible. The explicit root for the quadratic parameter works in the original base field itself, including if that quadratic splits there.

The remaining semantic steps are field substitution in the identities, the collinearity reduction, and the degree-three minimal-polynomial argument. The earlier finite-quotient method in [BoseFourPointObstruction.md](BoseFourPointObstruction.md) supplies a separate check.
