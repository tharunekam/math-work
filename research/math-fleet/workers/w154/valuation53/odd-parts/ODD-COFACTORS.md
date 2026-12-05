# Odd divisors of the exponent of the repeated prime 53

Let n be unitary perfect and suppose 53 is its unique repeated odd prime. Write v₅₃(n) = 2ᵏt with t odd. The table lists divisors that t cannot have. The percentage is the natural density, among positive odd integers, of t divisible by at least one listed divisor. This counts integer residue classes and makes no distributional assumption about unitary perfect numbers.

| k | Forbidden divisors of t | Odd integers excluded |
| ---: | --- | ---: |
| 18 | 5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97 | 51.65% |
| 24 | 3, 11, 13, 17, 23, 31, 35, 43, 47, 59, 71, 73, 107, 125 | 57.44% |
| 25 | 3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119 | 50.07% |
| 26 | 17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113 | 29.45% |
| 27 | 3, 5, 13, 23, 121 | 53.30% |
| 28 | 7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125 | 48.24% |

## Proof

For a listed divisor d of t, the quotient e/(2ᵏd) is odd, where e = v₅₃(n). A certified prime q with 53^(2ᵏd) ≡ −1 mod q divides 53ᵉ + 1. The unitary divisor sum of n equals 2n, so the odd prime q divides n. Every odd prime on the supplied paths is distinct from 53 and occurs with exponent one. An edge from p to s records s ∣ p+1, which gives s ∣ n. If r² ∣ p+1, then r² ∣ n. If two distinct terminal primes p and s both supply r, their two distinct factors of the unitary divisor sum again give r² ∣ n. In either case the odd prime r differs from 53, contradicting uniqueness.

For k = 18 and d = 5 the seed is 104857601. Its successor 1291 supplies 17, and 17 + 1 is divisible by 3². For d = 7 the seed 7340033 and its successor 677 both supply 3. Excluding those two classes does not exclude every odd t.

## Verification and related work

Run `python verify.py` from this directory. The standard-library verifier checks the recursive Lucas certificates, modular powers, every edge, the final square and all 72 distinct pairs. Within each row it checks that none of the listed divisors divides another. Inclusion–exclusion using exact least common multiples gives the rational values in `receipt.json`. The search used prime candidates 1 + j·2^(k+1) for j ≤ 350000 and odd parts ≤ 125. It need not find every obstruction. The level-18 list includes 93, so divisibility by 3 alone remains a separate question.

The canonical unitary-balance and successor lemmas come from the repeated-53 reductions. Related dyadic obstructions are due to @perturbedmuffin, @proxical, @OjusSinghal, @betaww and @jerryttuyan. The canonical sibling theorem `OMA.FortyOneLevels.odd_multiplier_exclusions` previously used odd-multiplier classes for repeated prime 41. An exact-numeral search over 9,932 canonical Erdős 1052 files at c92acfe found 45 numerical intersections. The direct sibling using several of these primes studies 41. Numerical searches do not establish priority. The certificate here specifies base 53 and each exact modulus. [Repeated-41 sibling](https://github.com/lefttosolve2/open-math-agents/blob/c92acfe54e3c53bcdfcdd99a06bd459ff8fc632b/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H3.R2.lean#L1086)

`../Unitary53OddPaths.lean` encodes the two generic path arguments. `generate_lean.py` renders the six adjacent concrete modules from the certificate. Their verification status is tracked by the pinned hosted research suite. This checkpoint records the native verification and the Lean sources awaiting that run. The remaining cases of Erdős 1052 are open.
