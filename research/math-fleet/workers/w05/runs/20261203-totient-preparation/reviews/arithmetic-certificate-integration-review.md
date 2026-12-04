# Arithmetic certificate integration review

**Pass for the two smoke theorems.** The checked source proves the totient of the specified binomial coefficient in each case. The receipt covers the two generated Lean declarations. The additional boundary cases below were checked at generation time.

## Arithmetic and theorem composition

For each input pair, the builder sets the width to the smaller of K and N−K. It factors the width successive positive integers ending at N, then subtracts the prime exponents in width factorial. Symmetry of the binomial coefficient justifies this shorter product. It rejects negative residual exponents, removes exponents equal to zero and compares the resulting product against Python’s independent binomial implementation. Distinct remaining prime powers yield the stated product of Euler factors. At width zero, both empty products equal one. The Lean binomial certificate uses the original K in the descending-factorial identity.

The Lucas component verifies primality of each retained base, directly for small primes and recursively using the prime divisors of p−1 for larger primes. The totient component applies Mathlib’s prime-power formula and its multiplicativity for coprime arguments. Each coprimality goal is checked on concrete integers. Applying congruence for Nat.totient to the checked binomial equality, followed by transitivity with the checked totient equality, gives the public theorem. Erroneous factor data, primality data or final numerals would prevent that composition from typechecking.

The composite builder derives theorem names from validated natural numbers and uses a fixed namespace. The standalone totient generator quotes the declaration names and restricts input names to distinct ASCII identifiers. Its optional prime namespace allows only dotted ASCII identifier segments. Tested eight invalid namespace shapes and five invalid record-name shapes. The original standalone smoke input with no namespace parameter still emits exactly the archived Smoke.lean, SHA-256 c051844a81babf5c6aacee0de54570f53b8fc833e6554705be3f797169ab4c31.

## Independent checks

- Rebuilt the two published input pairs in a fresh temporary directory. The arithmetic source, axiom-audit source and input records were byte-identical to the saved files. An independent totient calculation from the factor records agreed for both values.
- Checked every pair 0 ≤ K ≤ N ≤ 15, 136 pairs in total. Counting coprime residues directly agreed with the generated totients for every pair.
- Generated unit certificates for (0,0), (1,0), (1,1), (100,100) and (10^12,0). Repeated input pairs were deduplicated. Verified rejection of K>N, negative arguments, booleans, N>10^12 and K>100 including (101,101), for which the reduced width would be zero.
- Verified that the axiom-audit bytes equal the arithmetic source followed by the two intended print queries. The existing validation receipt records Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, exit code zero, empty stderr and 19.372 seconds. The receipt’s stdout equals the saved log. Each theorem lists only propext, Classical.choice and Quot.sound. Review used that run without launching another Lean process.

## Receipt and provenance

| File | SHA-256 |
| --- | --- |
| build.py | fd2f1c3bd61f7afcd3b8b328940b65a953be44e6204daf69390da5f58f171527 |
| smoke/input.json | 1661a44784581119a73450f89d1046776c10c149fd9816976aff8ef46c0dfb5b |
| smoke/Arithmetic.lean | a201ab1ca4b65fc72029bde11015370751f10c6db9baf30db4dff7fb53f8cd7c |
| smoke/Audit.lean | 94da41edfd45507da3de1d0b021d5cba3a8a289f4f31da956f1f0f375edd220f |
| smoke/Audit.log | 3beeab1bc9f9360247771aba6c97cb842f8c04ad486897f5d2401f3b5f09657e |
| smoke/validation.json | 3ab7e89b3e7dcdb12174a8ca57e3d9ef7bac5bfb9be884b3d069a96aef7abe89 |
| smoke/generation.json, refreshed | 597c291f2bd718e0c18571ea276c0952510b1e854aa13d44720e94107f5d0564 |

The generation manifest originally named the builder from before the K≤100 guard correction, SHA-256 68cbe68d606b549bd25d7bfdd73344f3a30974d95f024a431696d7fc83796cd1. After reproducing the output, I refreshed that single hash. The resulting generation manifest equals the fresh one byte for byte and binds all five generator/template hashes. The public source and audit digests agree between generation and kernel validation. Stronger performance claims for every allowed input would require additional evidence. This review concerns generic certificate infrastructure.
