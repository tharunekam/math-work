# Uniform prime-three columns

Session `sess-20261210-0037-a639`. Original argument: `sess-20261208-1450-91c7b2`.

[SunThreeColumnsA639.lean](../../../../lemmas/SunThreeColumnsA639.lean) constructs a single list of second exponents for the whole first-exponent window. Given a fixed natural n and β = 1 or 4, the list contains **exactly two distinct d below 9 when n % 3 = 1, and all nine otherwise**. For every listed d, every natural α and every b ≥ 2 with α·9^b + β·25^d ≤ n, the natural residual

    r = n − (α·9^b + β·25^d)

satisfies 3 ∤ r or (9 ∣ r and 27 ∤ r). In valuation language this means the exponent of 3 is zero or two. The actual formal statement uses divisibility; it does not import Mathlib or assert a separate padicValNat theorem.

## Why one list works

The first offset vanishes modulo 27 as soon as b ≥ 2. The second offset β·25^d permutes the nine residues congruent to 1 modulo 3 as d ranges from 0 through 8. When n is 1 modulo 3, the two usable residual classes are 9 and 18 modulo 27. For each other n, all nine residual classes avoid divisibility by 3. The finite kernel computation checks all 54 coefficient/input-residue cases. The general congruence proof uses the feasibility bound before rearranging natural subtraction.

The previous short-window existential results did not assert that the same d works for *every* feasible b. This uniformity allows independently chosen first-exponent lists to be combined across columns.

## Exact verification

[Run 48456995145, job 148847492761](https://github.com/tharunekam/math-work/actions/runs/48456995145/job/148847492761) accepted the complete module at `8f779d609c3be23064ef2a0b8ef692114f394dd1`. Source Git blob `94583576b3ab80f5ae834238effc0b4e64af036f`, 4,481 bytes, SHA256 `53b2acee44b4902e67b00e21a0c8034e8e9f13d6cab8dee38d17f001a88aae91`.

All eight commands exited zero. Official Lean 4.33.1 release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` compiled the source in 0.613 seconds with fatal warnings and implicit binders disabled; stdout and stderr were empty. All six named types and actual axiom sets passed in 0.251 seconds. The separate full `leanchecker --fresh --verbose lemmas.SunThreeColumnsA639` replay passed in 56.536 seconds. The six public reports use only propext, Classical.choice and Quot.sound.

[Original verification packet](accepted-linux/) · [Receipt reconstructed from the exact printed job JSON](printed-receipt.json) · [Independent arithmetic and source audit](arithmetic-review.json).

The original hosted ZIP has 24 members and 83,073 bytes, SHA256 `d0b58b868fdb9e50a9ab5650fad064f24913634b9dd580497a0ad818ccfb5674`. This is a verified finite support lemma. The simultaneous avoidance of the other primes, the count of distinct residuals, large-prime control and the registered Sun conjecture are separate obligations.
