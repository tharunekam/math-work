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

Write \(e=v_{53}(n)>0\) and \(k=v_2(e)\). Under the hypotheses of Ojus Singhal’s canonical `v53_restrictions`, the twelve candidate exclusions give the sharper disjunction \(k=12\), \(k=18\), or \(k\ge23\). Within the last branch they also remove 29, 32, 34, 36, 38, 40, 43, 45 and 49. The first conclusion follows by combining the new exclusions 19–21 with the canonical exclusion 22. The claimed bound in the open H-statements concerns \(v_2(n)\) and still requires an independent argument. The source comparison applies to the canonical snapshots stated above. [Canonical six exclusions and disjunction](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L383-L434)

## Fixed number of prime factors

@adammcarter’s canonical November 26 reduction proves `finite_finsets_prod_one_add_inv` at line 167, `finite_card_primeFactors` at line 223, and the root implication by finite union at line 307. Registered R48.H2 asks for a single uniform bound on the prime-factor cardinality for all unitary perfect numbers. Its quantitative sibling R48.H1 already has the first signed proof receipt under @tharunekam, sequence 36279. The earlier R6.H2.R2.H2.R2.H2 assertion deriving a dyadic bound from a fixed prime-factor count has a canonical proof file. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/619) · [Registered R48 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R48.lean)
