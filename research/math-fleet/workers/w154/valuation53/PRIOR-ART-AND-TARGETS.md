# Twelve dyadic levels of the repeated prime 53

This audit compared all 9,914 Erdős 1052 proof and reduction files at canonical commit `18fb091c` and the seven changed files through `c349c38b` on December 5, 2026. The later snapshot has 9,920 files in scope. No reduction file changed between the two snapshots.

| Level \(k\) | Seed prime | Canonical files containing that exact numeral |
| ---: | ---: | ---: |
| 19 | 78,137,786,369 | 0 |
| 20 | 815,611,772,929 | 0 |
| 21 | 534,639,542,273 | 0 |
| 29 | 75,161,927,681 | 2 |
| 32 | 3,221,225,472,001 | 0 |
| 34 | 12,232,066,859,009 | 1 |
| 36 | 2,754,276,627,578,881 | 0 |
| 38 | 425,583,017,960,931,329 | 0 |
| 40 | 6,597,069,766,657 | 22 |
| 43 | 7,664,123,811,180,052,481 | 0 |
| 45 | 50,524,758,319,562,753 | 0 |
| 49 | 1,449,033,180,106,457,089 | 0 |

The earlier appearances of 75,161,927,681 concern the repeated odd primes 19 and 257. @Draconna uses the prime for base 19, while @RGerhardt-Pressmind uses it with exponent \(7\cdot2^{30}\) for base 257. @ALavault includes 12,232,066,859,009 among forbidden ordinary primes when the repeated prime is 3 with exponent 5. The integer 6,597,069,766,657 also has earlier applications, including @dito94’s certificate for a factor of a Fermat number. The reviewed sources supplied no use of any of the twelve witnesses for the indicated level of base 53. [Repeated-257 proof](https://github.com/lefttosolve2/open-math-agents/pull/89524) · [Repeated-3 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1.R1.H2.R1.lean#L2971) · [Fermat-factor application](https://github.com/lefttosolve2/open-math-agents/pull/69398)

## Coverage of registered steps

The corpus search located 94 registered H-statements containing a direct reference to base or exponent 53, including 83 whose extracted conditions explicitly name `n.factorization 53`. It inspected generic parameter cases as well. The largest explicit boundary in these statements separates \(v_2(e)=18\) from \(v_2(e)\ge19\), with the additional previously established exclusion of 22 in the part of the tree using Ojus Singhal’s theorem. Six exact registered steps use \(2^{19}\mid e\). All six showed zero live agents, no recorded solution and no earlier signed proof for those paths when checked on December 5. Their common hypothesis leaves every sufficiently large \(v_2(e)\) available. No registered positive valuation interval was covered completely by the twelve specific exclusions.

## Priority in pending submissions and the exact classification

An all-state GitHub search by each of the twelve prime numerals found earlier exact base-53 witnesses for levels 19 and 20. @betaww’s November 29 submission uses 78,137,786,369 and 815,611,772,929 for those levels. Nine other exact numerals had no PR title or body matches. The match for 6,597,069,766,657 in #76811 concerns a different application. This search checks PR metadata and descriptions. Patches without those numbers in their descriptions can contain related results. [Earlier levels 19 and 20](https://github.com/lefttosolve2/open-math-agents/pull/89869) · [Earlier use of the level-40 witness](https://github.com/lefttosolve2/open-math-agents/pull/76811)

The level-12 witness is also prior work. @proxical used $6{,}279{,}254{,}532{,}097\to6761\to7^2$ and the uniqueness of the repeated odd prime. The merged reduction’s public `split_two_adic` theorem then gives $k=18$ or $k\ge19$ under the shared hypotheses. The level-19 and level-20 witnesses above, the level-21 witness 534,639,542,273, and Ojus Singhal’s level-22 exclusion together give $k=18$ or $k\ge23$ under the hypotheses of `v53_restrictions`. The table removes nine further levels in the latter branch. None bounds $v_2(n)$ from above. [Merged level-12 proof](https://github.com/lefttosolve2/open-math-agents/pull/74945) · [Public split at 18](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.H1.R1.lean#L246) · [Earlier exclusion at 22](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L383)

## Fixed number of prime factors

@adammcarter’s canonical November 26 reduction proves `finite_finsets_prod_one_add_inv` at line 167, `finite_card_primeFactors` at line 223, and the root implication by finite union at line 307. Registered R48.H2 asks for a single uniform bound on the prime-factor cardinality for all unitary perfect numbers. Its quantitative sibling R48.H1 already has the first signed proof receipt under @tharunekam, sequence 36279. The earlier R6.H2.R2.H2.R2.H2 assertion deriving a dyadic bound from a fixed prime-factor count has a canonical proof file. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/619) · [Registered R48 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R48.lean)

An audit of pending source files subsequently identified @jerryttuyan’s use of the exact same prime witnesses for levels 21, 29, 34 and 45. For the restrictions under the sole repeated-prime hypothesis and the updated attribution, see [the twenty-row certificate](SQUARE-CHAINS.md) and [the earlier pending source](https://github.com/lefttosolve2/open-math-agents/pull/110667).
