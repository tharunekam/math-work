# A ten-input certificate in degree 42

Use the polynomial basis for the quotient by P = X⁴² + X⁵ + X² + X + 1 over GF(2). A word represents its polynomial with the least significant bit as the constant coefficient. XOR represents addition. The Lean definition of multiplication shifts its first input once for each coefficient of its second input. When the shifted coefficient would reach degree 42, it adds the word 0x27, the low part of P.

For f(x) = x¹¹, the ten distinct words in Packed42Witness.roots all satisfy f(x+1) + f(x) = 1. They consist of five translation pairs. The exponent 11 is coprime to 2⁴² − 1, so this is a power permutation with differential uniformity at least ten. The example illustrates the all-width moment theorem on a field in the degree range of A401119.

## Field arithmetic

The finite arithmetic in frobenius_certificate checks each of the 42 successive squares of the residue of X, beginning and ending with X. Consequently P divides X^(2^42) − X, a square-free polynomial whose irreducible factors all have degrees dividing 42. Each proper divisor of 42 divides one of 21, 14, or 6, since the distinct prime divisors of 42 are 2, 3, and 7. The three carryless Bézout identities in bezout_certificates give gcd one between P and X^(2^j) − X for each of those three indices. Hence every irreducible factor of P has degree 42, which proves its irreducibility. This reasoning interprets the checked word arithmetic using the finite-field irreducibility criterion. [Doche, Finite Field Arithmetic, Lemma 11.29](https://koclab.cs.ucsb.edu/teaching/ecc/eccPapers/Doche-ch11.pdf)

PackedDerivative.criterion proves the general identity for every word width, nonzero increment, and word function. Its proof applies the generic finite enumeration theorem and verifies the translation, complete enumeration, distinctness, and cardinality assumptions. The moment sum runs over all outputs. Once a witness supplies a fibre with more than four inputs, the equivalence refutes the equality without computing the sums.
