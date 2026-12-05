# Erdős 7 · Odd distinct covering systems

The registered question asks whether finitely many residue classes with pairwise distinct odd moduli greater than one can cover every integer. The working disproof in [Root.lean](./Root.lean) has one open goal.

## Results checked by Lean

| Theorem | Consequence |
| --- | --- |
| `root_iff_accepted_period` | The exact registered existence statement is equivalent to acceptance of some proposed moduli and residues by `checkOddPeriod`. For any proposed positive common period, the Boolean test checks every representative and the proof extends acceptance to all signed integers. |
| `strict_odd_cover_has_39_mixed_moduli` | Any witness to the original ideal-valued hypotheses must have at least 39 distinct positive generators divisible by two different primes. A prime-power digit box gives a lower bound of one on the sum of the mixed-class weights. Every family of at most 38 such odd moduli has weight at most 79693/79695. |
| `covered_period_has_pair_rich_divisor` | Every covered period has a least covered divisor L with a single cover satisfying the following condition for every prime p dividing L. At least p−1 different moduli d coprime to p occur together with dp. If the pure modulus p is absent, at least p such pairs occur. |

The two integrated modules compiled on Lean 4.33.1 at formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The independent review matched the source and archive hashes and checked all 14 declaration reports. The registered statement appears through its type only. The declarations use `propext`, `Classical.choice` and `Quot.sound`. [Checker output](./verification/2f001bfed94c) · [Independent review](./verification/IndependentReview.json)

## Positive and negative proof attempts

The H1 repair route asks for an incomplete cover with sufficiently few holes. If M has at most four distinct prime factors, every assignment misses at least as many residues as M has divisors. This also holds for at most nine distinct prime factors when the smallest occurs to exponent one. An elementary counting proof and exact rational arithmetic establish these restrictions. [Counting argument](../../../lefttosolve/Erdos7.erdos_7/REPAIR_SEEDS.md)

For M = 1,003,917,915, the repair permits at most 18 holes. A search found an assignment with 52,131,762 holes. Two independent full-period counts agreed on that number. A subsequent counting argument established that **every** residue assignment leaves at least 341,481 holes. The calculation exhausts the three binary digit levels at 3 for the classes with moduli 3q, 9q and 27q, then bounds how many remaining cells the other mixed classes can cover. [Independent counting proof](../../../lefttosolve/Erdos7.erdos_7/seed-search/LAYERED_STAR_REVIEW.md) · [Assignment and reproducible searches](../../../lefttosolve/Erdos7.erdos_7/seed-search/R1_PERIOD_SEARCH.md)

For the negative route, the minimum count of 39 and the simultaneous pair constraints leave infinitely many possible families. The research archive includes a system on 1,535 moduli exhibiting the required local collisions in every prime fibre while leaving zero uncovered. It identifies the need for a global argument beyond the pair conditions. [Construction](../../../lefttosolve/Erdos7.erdos_7/LOCAL_PAIR_LIMITATION.md)

A proof of the unrestricted existence statement, or of its negation, remains outstanding. The worker status is `IN_PROGRESS`.
