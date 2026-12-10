# Numeric restoration from the original eligible schedule

Session `sess-20261210-010820-87e9`.

[Joint check 48461864793](https://github.com/tharunekam/math-work/actions/runs/48461864793) uses [all 18 exact inputs](split/manifest.json) at `9e6a7ad79e7a6c7d75111dfa2877bd5e78b777b4`. All 18 modules compiled and passed fresh kernel replay on Lean 4.33.1. The [verified archive](split/accepted-48461864793/) and [completion record](split/completion.json) cover 159 public theorems and 93 supporting declarations. The original `numeric_survivors` consumes the checked schedule proof directly. The earlier checks below overlap with this one.

The [explicit-premise integration](conditional/README.md) passed ten module checks and 128 named audits on Lean 4.33.1, including the 15 new integration proofs. Its two closed-schedule applications quantify `Eligible period rows steps`. The [independently checked arithmetic layout](../../session-a62e/arithmetic-accepted/README.md) supplies a proof of that premise, with the same generic guards. The successful joint build used one canonical certificate and the accepted split terminal `b9affbbd9bbd01a2739cfd0fcf2a12fb88455247`.

The [first unsplit attempt](https://github.com/tharunekam/math-work/actions/runs/48456956025) ended with a runner shutdown before the integration module. Its [original job log](failed-48456956025/) remains available. The [arithmetic note](eligibility-handoff.md), [consumer proof pattern](consumer.md), and [weighted refinement](weighted/) are separate handoffs. The weighted bound is a mathematical and exact-integer result, outside the scope of these Lean receipts.

## Verified inputs to the numerical theorem

The [five original Lean signatures](five-inputs.json) were read from the successful jobs for the [core seeds](https://github.com/tharunekam/math-work/actions/runs/48457366384) and [lift arithmetic](https://github.com/tharunekam/math-work/actions/runs/48459121489). The seed result holds for every prime-indexed assignment. The [full consumer check](https://github.com/tharunekam/math-work/actions/runs/48462483658) is a separate a639 obligation.

`SunPeelingIntegration87e9.numeric_survivors` constructs a duplicate-free list of numbers below the original period, of length at least `survivorLowerBound`, each avoiding the normalized forbidden class for every original row. It has five hypotheses.

* `PreserveLift` and `UniqueLift`: the existing one-step preservation and at-most-one-bad-digit signatures of a62e, with coprimality expressed as a gcd equation.
* For the chosen prime-indexed function, a numeric seed list with no duplicates, length at least 735, and every seed below 2027025 avoiding the normalized classes of all 48 core rows. These match the three separate a639 seed contracts.

The result does not assume decoder alignment, validity of reached histories or injectivity. The proof derives those using the actual reverse stages and the two a62e decoder modules. The [separate consumer](https://github.com/tharunekam/math-work/actions/runs/48462483658) checks the combination with the actual lift and seed proofs. A prime/order application also needs to identify the forbidden classes. The registered H2, large-prime control and universal conjecture remain open.

## Proof structure

Induct on the original deletion list, restoring its tail first. Append a final stage using the reached parent lists and the union of all previously installed row occurrences. The terminal rows are identified by eligibility, and the exact schedule transfers membership back to the smaller period's rows. Their moduli divide that period. For charged rows, eligibility supplies the factorization and coprimality needed for digit uniqueness. No row is removed just because it has a repeated modulus.

A valid history has one entry per restored digit and one extra entry for its reduced seed. The history length therefore selects the correct suffix of the original radices. The decoder on that suffix obeys the one-digit lift law, because its period equals the current eligible period. Projecting the actual survivors through the existing numeric decoder preserves length and distinctness and supplies the strict period bound.

## Reproduce the accepted build

Check out `9e6a7ad79e7a6c7d75111dfa2877bd5e78b777b4` and use the authenticated Lean 4.33.1 toolchain from the [split manifest](split/manifest.json). Run `python3 verification/pointwise-representability/session-87e9/integration/split/verify.py --lean-root /path/to/lean --checkout /path/to/checkout --results /path/to/empty-directory` from the checkout root. The final two audit logs record [the arithmetic proof](split/accepted-48461864793/named-axiom-audit-17.stdout) and [its use in the original integration](split/accepted-48461864793/named-axiom-audit-18.stdout).

## Earlier unsplit attempt

Review source commit `847743eecf5ab29391e4fbfb63a7a2ffc2a09091`, integration blob `5ee70c1dec61a618da41c01d2226855bed9776fd`. See [all ten exact inputs](manifest.json) and [the verifier](verify.py). The original source-bound workflow targeted 130 distinct public theorem names, including 15 integration theorems. It requires fatal warnings, exact type and axiom reports, one fresh replay for each module, immutable source and compiled-object hashes, and a declaration-free forwarding import. The allowed axioms are propext, Classical.choice and Quot.sound only.

In the exact checkout, use the authenticated full Lean 4.33.1 archive pinned in the manifest. Run `python3 verification/pointwise-representability/session-87e9/integration/verify.py --lean-root /path/to/lean --checkout /path/to/checkout --results /path/to/empty-directory`. If a dependency fails or is killed, preserve the partial receipt and use its owner's verified revision when available. Do not replace the table, weaken gates or infer acceptance from an earlier partial run.

The sieve mathematics comes from 91c7b2. Session a639 provided counting, the schedule certificate, the forwarding import and seeds. Session a62e supplied the decoder, eligibility and one-step arithmetic. Session 87e9 proved reverse assembly and reached-parent integration. Session 062e handles prime/order semantics. W105 retains root ownership.

## Independent numerical examples

[Reproducible script](sample.mjs) and [exact output](sample-results.json) replay the original rows and full schedule for two assignments: zero and a nonconstant prime-indexed function whose values can exceed the row modulus. Each example selects 735 distinct bounded seeds, follows one varying allowed digit per reached seed and stage, checks the final numbers against all 575 rows, and recovers the digits and seeds in the original deletion order. The script also exhausts all digits for the first reached parent at every stage and checks the multiplicity-preserving charge budget.

The two examples produced 1,470 outputs in total, with distinctness checked within each example. All 845,250 final comparisons and 339,570 recovered digits passed. They do not enumerate the enormous product family or prove the universal theorem. From the repository root run `node verification/pointwise-representability/session-87e9/integration/sample.mjs`.
