# Geometric endomorphisms of all seven genus-two Jacobians

The Jacobian of each discriminant curve in JACOBIAN_RANK_LOWER.md has geometric endomorphism ring Z. In particular it is absolutely simple and its geometric Néron–Severi rank is 1. Combining this with the certified rational ranks ≥3 excludes the usual rank condition for quadratic Chabauty on these Jacobians, r < g+ρ−1. These constraints leave covering collections and rational-coordinate problems on other curves available.

For the first six ratios the three good primes in the table give an irreducible sextic, a linear factor times an irreducible quintic, and a factorization of lengths 1,2,3 or 1,1,1,1,2, respectively. This is checked by squarefreeness and the gcd degrees against all T^(p^j)−T for 1≤j≤6.

| Ratio | Irreducible | Type (1,5) | Contains a transposition after an odd power |
|---|---:|---:|---:|
| 2 | 7 | 13 | 71 |
| 3 | 7 | 11 | 23 |
| 4 | 7 | 11 | 37 |
| 6 | 11 | 13 | 131 |
| 12 | 7 | 23 | 97 |
| 3/2 | 7 | 11 | 59 |

Thus each Galois group is transitive on six roots and contains a 5-cycle. The stabilizer of the remaining root is transitive on the other five, giving double transitivity. Conjugation of a transposition therefore gives all transpositions. The group is S₆. Zarhin's characteristic-zero theorem for hyperelliptic Jacobians with Sₙ Galois action, n≥5, gives geometric endomorphism ring Z. Source: Yuri Zarhin, "Hyperelliptic Jacobians without complex multiplication", Math. Res. Lett. 7 (2000), https://arxiv.org/abs/math/9909052 .

For 4/3 the conjugate-cubic factorization prevents this argument. Instead write π for geometric reduction Frobenius as an algebraic number of absolute value √p, with polynomial X⁴−a₁X³+a₂X²−pa₁X+p². Direct point counts of the curve over the two finite fields determine a₁,a₂ as follows. The formulas are D=a₁²−4(a₂−2p) and N=(a₂+2p)²−4pa₁².

| p | #C(Fp) | #C(Fp²) | a₁ | a₂ | D | N |
|---:|---:|---:|---:|---:|---:|---:|
| 19 | 24 | 418 | −4 | 36 | 24 | 4260 |
| 29 | 32 | 778 | −2 | −30 | 356 | 320 |

The real quadratic number U=π+p/π has polynomial X²−a₁X+(a₂−2p), generating R=Q(√D). The field of π is R(√(U²−4p)). The norm to Q of U²−4p is N. Neither N nor ND is a rational square, so N is nonsquare in R, and U²−4p is nonsquare there. Furthermore its two conjugates give distinct quadratic extensions of R because their product is the nonsquare N. The quartic K=Q(π) is therefore non-Galois, with unique proper nontrivial subfield R. Two distinct quadratic subfields would generate a Galois biquadratic extension.

In both rows p does not divide a₂, giving ordinary Newton slopes 0 and 1. No positive power of π is real, because a real Weil number of the weight of πᵐ must be ±p^(m/2), which has only slope m/2. It follows that every positive power of π still generates K. On a rational ℓ-adic Tate module (ℓ≠p) its minimal polynomial has full degree four with distinct roots, so its centralizer has dimension four. Every geometric endomorphism of the finite-field Jacobian is defined over a finite extension and commutes with such a power. Finite dimensionality lets one use a common power for a basis of all geometric endomorphisms. The algebra already contains K and hence equals K.

Specialization at good reduction injects the characteristic-zero geometric endomorphism algebra into both quartic fields. They have distinct unique quadratic subfields Q(√6) and Q(√89), so their only common abstract subfield is Q. Thus the geometric endomorphism ring is Z. The principal polarization identifies the rational Néron–Severi group with the Rosati-symmetric part of the endomorphism algebra. The stated Chabauty comparison uses the standard rank inequality, e.g. J. Balakrishnan and N. Dogra, https://arxiv.org/abs/1601.00388 .

Reproduction: run python3 endomorphism_check.py. The script uses only the standard library and adjacent arithmetic helpers. Its JSON receipt includes the modular factorizations and both finite-field point counts.
