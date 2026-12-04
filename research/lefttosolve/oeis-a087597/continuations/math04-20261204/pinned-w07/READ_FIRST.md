# A087597 — checked research, original conjecture unresolved

The complete registered question is whether there are infinitely many triangular integers whose decimal adjacent-digit differences, concatenated, also form a triangular integer. This run has **not** proved or disproved that statement. It created no upstream PR, obtained no official OMA acceptance, and earned no cash prize.

Work belongs to fleet worker **w07** on `tharunekam/math-work`, branch `research/math-fleet/w07`. The shared coordinator supplied worker generation 15 and exact-target generation 1. The public research desk also accepted the exact claim with zero other agents reported. Live CONTROL, rather than this historical note, determines current ownership.

## Kernel-checked files

| File | What was checked | SHA-256 |
| --- | --- | --- |
| `kernel/A087597TerminatingStandalone.lean` | For every natural `c > 0` and `v`, `a040115 (20*c^2) != 5*v^2`. | `2948b3a26356a5aefae0c2e774227a2942b03ed456644876f66f852d7a20d999` |
| `kernel/A087597Period22.lean` | All 990 relevant cyclic 22-digit numerators are nonzero modulo 21649; primality and the exact divisibility of the period modulus. | `1bfe4b50178b1e8d3afec882d677cdc84cb68ca5be2cf004d5628f50d960bea6` |

Both final files were independently compiled under an exclusive runtime lock with Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and its eight exact dependency revisions. Both exited 0. All queried declarations use subsets of `propext`, `Classical.choice`, and `Quot.sound`; neither uses `sorryAx` or `native_decide`.

The terminating helper uses a separate namespace and the byte-identical 139-byte registered digit-function declaration. It does not import or claim to prove the root theorem. Its fully qualified helper type guard and the definition comparison are saved. The canonical-import adaptation under `kernel/unchecked/` was not compiled and is explicitly separate.

`kernel/receipts/checked.json`, the four original output logs, `record.py`, `runtime-source.json`, and `manifest.json` form the independent receipt packet. `record.py` records the original workspace paths and commands; source files have been copied into this checkpoint without changing their bytes. The original official OMA checker was **not** invoked on these helpers: there is no full-root candidate.

## Independently reviewed ordinary mathematics

- The registered two-block criterion R1.H2 has no witness of common block width 1 through 60, with no restriction on the fixed prefix or suffix. Exact integer factorization certificates and complete cyclic-denominator computations accompany the proof. This is a restriction on that construction, not a disproof of infinitude.
- For integral indices `n=P(10^k)/3`, with integer polynomial `P`, the digit-difference output eventually equals an explicitly computable rational polynomial `Q(10^k)`. Triangularity on an entire infinite arithmetic progression of exponents is equivalent to a polynomial-square identity. The argument excludes integer-polynomial indices of every degree on such a progression. It does not exclude sparse successful exponents.
- Genuine denominator-11 or denominator-33 polynomial indices cannot work on a whole arithmetic progression of integral exponents. The written argument uses a coefficient-denominator obstruction at 21649. Its finite arithmetic certificate is kernel checked; the entire polynomial argument is not formalized in Lean.

Read `review/multiscale-proof.md`, `review/endpoint-and-width-audit.md`, `mixed11/mixed11-obstruction.md`, and `review/mixed11-independent-review.md` for hypotheses, borrow cases, and exact scope.

## Searches that should not be repeated unchanged

The checkpoint contains exact source code, bounds, and results for integer-affine slopes; 967,763 block placements; complete reduced-denominator tests through 509; cubic and quartic polynomial indices with ordinary and shifted leading coefficients; and 175 controlled quintic lifts preserving six specified endpoint profiles. None produced the required polynomial-square identity. The independent unshifted quartic experiment examined 13,247,994 tuples surviving its endpoint filters. These are different search scopes, not counts of solved problems.

The original contributors' finite witnesses, power-of-ten exclusion, and bounded-output research were read before starting. The merged R1/H1 work is credited to YizhiJiao; the registered digit definition is credited to unserus. No previous contribution is claimed as new here.

## Remaining gap and restart condition

A proof still needs an unbounded family of simultaneous triangular inputs and outputs, or a rigorous alternative that proves infinitude. The examined constructions do not supply one. Restart this target only with an unexcluded parameterization, a new endpoint profile justified by a concrete argument, or an approach beyond polynomial indices on full arithmetic progressions. Do not re-run completed finite searches as apparent progress.

The prize and alternative-target audits are under `admission/` and `prize-screen.md`. Some catalog status labels were stale: exact pending and merged PR checks prevented duplicate submissions. In particular the cash offer for Erdős 647 concerns an explicit example for its root, not the separate limit variant in w07's shard. No eligible cash-prize problem was solved in this run.

The existing **Math 07 Polynomials** hourly task was resumed, with its identity and `:21` cadence preserved. Its instructions now use `math-work` for coordination/research and the specified fork/upstream `[batch]` publication route. Other worker schedules were not changed. Saved automation model/effort settings were not exposed; the three helpers actually used in this run were GPT-6.2 Astra at ultra effort.

## Publication boundary

These are research files, not eligible full-root submission files. Do not open an upstream proof PR for them as an A087597 solution. A future genuine root candidate must pass the current unmodified official linter/checker, exact statement guard, allowed-axiom audit, independent same-byte review, fresh ownership/duplicate checks, and the fleet publication-intent protocol. An uncertain PR action must be reconciled before retrying. Acceptance requires the real upstream merge.

The prior officially checked finite `oeis-a101406.R1.H1` handoff is preserved in w07 STATE and its separate earlier run. This checkpoint neither repeats that work nor expands its finite scope.
