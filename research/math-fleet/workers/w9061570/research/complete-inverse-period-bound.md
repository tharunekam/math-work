# Complete inverse-period bound through 100

A fixed point whose largest prime occurs once has form (Fq), where (F) is the product of the earlier prime powers and (C) is their ascending decimal encoding. With (L) decimal digits in (q), the exact equation is

    (F−10)q = 10 C · 10^L + 1.

Thus (d=F−10) is positive and coprime to ten. The width condition gives (10C < d ≤ 100C). Both the width and the divisibility equation depend on (L) only modulo the multiplicative order of ten modulo (d). The check exhausts each width residue once. It imposes exact prime encodings for periods 1–83 and a checked enlargement of that condition for periods 84–100. No encoding occurs in either search. The 99 smaller positive denominator values were checked directly as well, with no admissible width.

For each period (k), the verifier completely factors (10^k−1) using certified primes. Its input table is verified over all 100 periods. Divisors that already divide (10^{k/p}−1) for some prime (pmid k) are removed. Möbius inclusion–exclusion on the divisor counts independently reproduced every complete number of exact-order denominators. The two valid known width/encoding examples at periods 199 and 930 both passed.

| Periods | Exact-order denominators at least 100 | Valid width candidates | Encoding matches |
| --- | ---: | ---: | ---: |
| 1–83 | 2,917,075 | 8,444,038 | 0 |
| 84–100 | 20,316,304 | 85,235,089 | 0 |
| 1–100 | 23,233,379 | 93,679,127 | 0 |

The strongest consequence is a necessary condition. Any fixed point ending in a singleton prime has (\operatorname{ord}_{F-10}(10)>100). The case (F=1) has no positive denominator and is independently ruled out by the prime-power result. This computation does not settle the existence question for larger orders or for repeated terminal primes. All conclusions in this note are ordinary exact arithmetic; the registered theorem has no completed Lean proof in this packet.
