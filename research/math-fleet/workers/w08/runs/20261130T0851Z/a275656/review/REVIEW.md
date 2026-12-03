# Independent review: A275656 finite obligation H1

**Verdict: PASS for the exact statement, all 200 witness identities and order constraints, complete candidate source, expanded guard and supplied original static-lint evidence. Actual hosted Lean compilation and its axiom audit remain pending.**

This is a review of a certificate for the existing finite obligation. The reduction's recorded prior finite-verification credit remains **@dogaozden**. No novelty or unrestricted-conjecture claim is made.

## Literal obligation and source identities

The registered H1 is

\[
\forall n\in\mathbb N,\quad n\le200\to\bigl(0<n\to
\exists k,x,y,z\in\mathbb N,\quad
x\le y\ \land\ y\le z\ \land\ 4^k(1+x^2+y^2)+z^2=n\bigr).
\]

The required cases are exactly n = 1 through 200. The n = 0 implication is vacuous. All four witnesses are natural numbers and may be zero, including k. Both ordering conditions are required; z is outside the factor `4^k` and cannot be freely exchanged with x or y. The parentheses around `1 + x^2 + y^2`, the base 4, and the exponent k are preserved literally.

The controller-authenticated admission binds these source bytes at main `0359fcdc807047ee0eda3b5c83418506e3ac8874` and at the pinned official-checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd`. I recomputed their hashes and Git blobs and checked the author's copies against them.

| Source | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| Reduction | 839 | `aa728e0cac2aa08c9b96611a0c7d547af5e23df3eb12f0a6f02d8582508381c1` | `09b71544e25514078575e140b5f17aac66acd2fd` |
| Parent statement | 1210 | `146728d0c0647478db5504c2edd53196700b90708fb706e6a86b6372b32fcc95` | `442aa152831527e61c04486d538399adb43536d7` |

The main commit above is the statement/reduction pin, not a proof-source commit S. This review freezes the candidate by exact bytes; a subsequently assigned S must be bound separately. The parent's existing theorem ends in its placeholder. H1's definition and the candidate's explicit construction do not invoke that theorem; the actual compiled axiom report still needs to establish the final dependency closure.

## Frozen proof and guard

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `proof.lean` | 10751 | `848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0` |
| `witnesses.json` | 17533 | `80a56ae3728a3e6a405e198d70df5d781d31e51ce1b86704bb3854406b93f6d4` |
| `literal_guard.lean.txt` | 173 | `680ef62ca5bd8a919a0fd0ecefa09ec85cc7c93f82c107d8d0647ad7b1fe98d9` |

The proof's Git blob is `32e868cd2bc45ad7e32ad61b4cd17186292ef291`. It imports the exact reduction and declares `OMA.solution : OMA.R_oeis_a275656_R1.H1`. After introducing n, its upper bound and positivity premise, `omega` derives `1 ≤ n`; `interval_cases n` supplies the 200 cases. Each branch has an explicit `(k,x,y,z)` and ordinary `norm_num` for the two inequalities and exact identity.

I reconstructed all 10751 bytes from the inspected header and independently checked rows. There are exactly 200 ascending branches and no additional source code, resource option, native evaluator, admitted proof or new axiom. The prior contributor credit is retained in the header.

The expanded guard ends with `_root_.OMA.solution` and matches the pinned H1. The comparison removes formatting whitespace and only the redundant parentheses around the complete `0 < n → ...` consequent; Lean's implication associates to the right. Arithmetic parentheses and every mathematical token remain unchanged.

## Independent arithmetic check

The author uses direct lexicographic enumeration of the complete 2720-tuple box `0 ≤ k ≤ 3`, `0 ≤ x ≤ y ≤ z ≤ 14`. This review instead works backwards from each n:

1. Enumerate z with `z² ≤ n−1`, since the first summand is positive.
2. Let `r = n−z² > 0`. Repeated exact division by 4 enumerates every possible k for which `r = 4^k q` with positive integer q.
3. Set `s = q−1`. For each `0 ≤ y ≤ min(z, floor(sqrt(s)))`, compute the integer square root x of `s−y²`; keep it exactly when `x² = s−y²` and `x ≤ y`.

Every valid quadruple occurs in this inverse procedure, and each retained quadruple is checked against the original expression using repeated multiplication. The divisions here are exact algorithmic operations; the theorem itself contains no division. The global bounds are complete because `4^4 = 256 > 200` and `15² = 225 > 200`; ordering bounds x and y by z.

All 200 required n have witnesses. Exact representation counts range from 1 to 8, and the first thirteen counts `1,1,1,2,2,1,1,1,2,2,1,2,3` agree with the supplied statement. The independent selection gives **55 witnesses different from the author's choices**. All 200 author witnesses separately satisfy natural-number domains, both inequalities and the exact equation.

Both constructions give `(0,0,0,0)` at n = 1, namely `4^0·1 + 0 = 1`, and `(1,0,0,14)` at n = 200, namely `4·1 + 196 = 200`. These endpoints confirm that zero witness coordinates and the upper boundary are retained.

Reproducible local evidence is saved as `independent_enumeration.py`, `INDEPENDENT_ENUMERATION.json`, `verify_candidate.py` and `CANDIDATE_CHECK.json`. These scripts neither import the author's generator nor invoke Lean.

## Original lint evidence and remaining gate

The supplied original lint result has `ok: true`, no errors, and the exact canonical file, target, theorem, import and prerequisite. Its binding records exit 0 and the same proof hash. The staged checker Git blob is the original `914bb07844255fbc60d56444be5cb9542ddf0823`, SHA-256 `6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee`.

I inspected the staging script's complete delta from the previously reviewed finite-candidate lint runner: only this target's paths, exact source/proof identities and corresponding provenance text change. Its checker invocation and sealed complete-data staging are unchanged. The proof and prerequisite files are exact regular-file bytes; catalogue contents are not modified. I did not rerun lint.

The remaining gate is an actual hosted run of the unmodified official checker against this frozen source, with the exact root-qualified target guard, successful compiler/checker exits, pinned environment and permitted transitive axioms. This review makes no runtime, PR, merge or coordinator-acceptance claim. H2 for n > 200 and the unrestricted parent remain separate obligations.
