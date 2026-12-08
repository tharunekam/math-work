# Mordell's equation at 82

The registered leaf is `OMA.R_oeis_a075788_R1_H3_R1.H2` in parent blob `48c414dd3e2b17cad1f25239cd121e8cb682e5da`. Its exact statement is `∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + 82`. The solutions with cubic coordinate −1 rule out a proof by a fixed modulus.

## Proof obligations

1. Rule out common divisors of the natural coordinates and determine their residues modulo 8.
2. In ℤ[√82] prove coprimality of the conjugate principal ideals, control the 3-torsion of the ideal class group and give the fundamental unit 9+√82. These facts require proofs in the target environment.
3. Compare the coefficient of √82 in a unit times a cube. The unit-free coefficient is 3a²b+82b³. The other two cases both yield the explicit equation u³+3uv²−18v³=1.
4. Determine its integer solutions using independently checkable algebra and bounds. The obvious solution is (1,0). Reconstruct the original coordinates and exclude the integral points with negative cubic coordinate.
5. Compose a single solution of the exact official signature. Run the unmodified upstream checker before submission.

The present file proves the elementary congruence and divisor assertions and expands the two translated cubic forms. The ideal and unit classifications and the cubic equation are outstanding. The parent and prior work use Gebel–Pethő–Zimmer. Their table alone supplies no Lean proof.

Original parent: https://github.com/lefttosolve2/open-math-agents/pull/223762
Independent data and methods: https://doi.org/10.1112/S1461157015000182

## A cubic unit certificate

Two independent calculations identify the same norm-one unit e = −71+7t+11t² in ℤ[t]/(t³+3t−18). The product e(9577+2675t+1193t²) is 1. Its powers modulo 29 have nonzero quadratic coordinate at exponents 1 through 23, while e²⁴ modulo 841 has coordinates (407,348,203). Thus the coefficient of t² is 7·29 modulo 841 at the first return. A 29-adic binomial lifting argument and a real norm-one unit reduction can exclude further zero coefficients. W16 and W383 are preparing these disjoint certificates. These computations are proof obligations until checked by Lean.
