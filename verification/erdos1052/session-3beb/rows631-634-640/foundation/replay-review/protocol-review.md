# Erdős 1052 replay recovery: independent protocol review

Reviewer: `/root/audit_prs`, session `sess-20261214-0600-3beb`.
Scope: original packet rows 631, 634, and 640. No Lean process was run for this review, no proof source was edited, and no workflow was launched.
Status: **protocol reviewed; recovery runner implementation review pending**.

## What is established

The original row631 explicit type gate passed with Lean 4.33.1, exit code 0, no stderr, 46.820 seconds, and peak sampled RSS 267328 KiB. The independently authored guard disables implicit auto-binders, uses root-qualified canonical constants and explicit `@` applications, and checks all three original propositions. The printed expanded types refer to the original ordinary-row index 244, base 9749, original certificate, exponent 53, and unresolved count zero.

The printed axiom lists are exactly:

- position: `propext`;
- accepted: `propext, Classical.choice.{u}, Quot.sound.{u}`;
- closed: `propext, Classical.choice.{u}, Quot.sound.{u}`.

The universe annotations belong to the printed constant instances. Removing their terminal `.{...}` suffix yields only the allowed names `propext`, `Classical.choice`, and `Quot.sound`. This is a parser repair, not a change to a Lean proposition, proof, imported declaration, or successful checker output.

The pushed row631 review snapshot and compiled manifest contain exactly 23 unique proof-module paths. Their source SHA-256, source byte count, object SHA-256, and object byte count agree for every module. This comparison was independently repeated on the retrieved JSON. It does not substitute for the later replay gate.

Primary evidence is pinned to math-work commit
[`32049b3a952a5d78df0eb3d8497e9c4c9f778a66`](https://github.com/tharunekam/math-work/commit/32049b3a952a5d78df0eb3d8497e9c4c9f778a66):

- [Explicit guard](https://github.com/tharunekam/math-work/blob/32049b3a952a5d78df0eb3d8497e9c4c9f778a66/verification/erdos1052/session-3beb/rows631-634-640/foundation/Row631ExplicitContracts3beb.lean), Git blob `4574750726e405160de7d80e5a5343eb25f35c08`.
- [Successful guard output](https://github.com/tharunekam/math-work/blob/32049b3a952a5d78df0eb3d8497e9c4c9f778a66/verification/erdos1052/session-3beb/rows631-634-640/foundation/row631-independent-v1/explicit-contracts.stdout.log), blob `f436b91a81769d3858908f143930ad5ce73d63ad`.
- [Review snapshot](https://github.com/tharunekam/math-work/blob/32049b3a952a5d78df0eb3d8497e9c4c9f778a66/verification/erdos1052/session-3beb/rows631-634-640/foundation/row631-independent-v1/review.json), blob `dc824b99d92b6ad5b7686576c8a8af28f0bc01e3`.
- [Compiled manifest](https://github.com/tharunekam/math-work/blob/32049b3a952a5d78df0eb3d8497e9c4c9f778a66/verification/erdos1052/session-3beb/rows631-634-640/row631/compiled-modules.json), blob `69b1441534c3436383b99a699c55ae36335e0fd9`.

## Incomplete fresh replay and exit-status defect

The guardian reported an observed tool-output receipt for row631's subsequent full fresh replay: exit code -9, 113.987 seconds, peak sampled RSS 422640 KiB, `stopped_by: null`, empty stdout and stderr. This coincided with the executor reconnecting and then becoming unavailable. The final receipt file and updated report were not yet remotely archived when this review began.

That evidence establishes an incomplete process execution. It does **not** establish a logical kernel rejection, the 300-second watchdog firing, the 3500-MiB watchdog firing, or an accepted fresh replay. The precise cause of the operating-system signal is not established.

The fetched [one-off resume script](https://github.com/tharunekam/math-work/blob/32049b3a952a5d78df0eb3d8497e9c4c9f778a66/verification/erdos1052/session-3beb/rows631-634-640/foundation/resume_row631_fresh.py), blob `5b963fedab1bcb5db067b71127e7c051bbcc6813`, correctly records a failed fresh phase in its JSON, but reaches the end of Python normally and thus exits 0 even after a failed checker. An external workflow must not use that script's process success as proof acceptance. The locally prepared generic `verify_row.py`, supplied verbatim by its author because the executor is unavailable, returns a nonzero process code for a failed fresh phase. Its independently fetched source is not yet available, so the new hosted runner remains the implementation to review.

The recovery runner must fail closed: every accepted phase requires both `exit_code == 0` and `stopped_by is None`. Any missing receipt, signal, timeout, RSS stop, source/hash mismatch, forbidden axiom, or incomplete coverage must produce a nonzero wrapper exit and a non-accepted report. A failed process must never be silently retried under the same receipt prefix.

## Source-checked replay semantics

I independently retrieved the exact SDK's [LeanChecker source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean), Git blob `48cb20f85c581365e425e803b2cb9352d07eb29b`.

At Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:

- Ordinary mode loads the target module's imported environment, collects the target's new declarations, and replays those declarations with the kernel.
- Fresh mode imports the target, then replays all its environment constants into a newly empty environment.
- Ordinary target selection includes descendant module names having the supplied name as a prefix. Supplying exact leaf module names and checking the declared coverage avoids accidental multi-module scheduling.
- The checker reads server/private object parts when present. Every project object part used by the replay must therefore be bound to the reviewed source, or unexpected `.olean.server` and `.olean.private` files must be rejected.
- This is a separate replay using Lean's own kernel, not an external independently implemented verifier.

The proposed partition preserves the intended import coverage if all of the following phases complete successfully against one immutable object graph:

1. `leanchecker --fresh -v PureNumericDefault`. The hash-bound original foundation directly imports 32 `Init` / `Init.*` modules, and no other project module. A successful fresh foundation replay closes that standard-library import environment.
2. Ordinary replay of `lemmas.H3ResidualF2f3.Composition`, which imports the exact foundation.
3. Ordinary replay of `lemmas.H3SegmentedF2f3.Adapter`, which imports the exact composition layer.
4. Ordinary replay of the row's `Data`, `Initial`, all 20 `Segment000` through `Segment019`, and `Assembly` modules.
5. The explicit root-qualified type and allowed-axiom guard against those same objects.

That is 26 project replay modules per row: one fresh foundation, two adapters, and 23 row modules. The prior foundation check in ordinary mode cannot replace phase 1. Replaying Assembly alone in ordinary mode cannot replace checking its imported segment declarations.

Partitioning changes the scheduling of the replay, not the mathematical target or proof sources. It is not equivalent to a single fresh-process receipt and must be labeled as complete partitioned replay of a frozen import graph.

## Required hosted-runner invariants

The implementation review will check:

- Exact Lean version and commit, pinned executable provenance, and immutable source hashes for the foundation, adapters, row modules, original statement, and explicit guard.
- A fresh output directory per isolated job; strict source compilation with warnings treated as errors; one thread; actual per-process RSS capped at 3500 MiB; at most 300 seconds per process.
- Explicit complete import coverage; no silently trusted project module; no hidden object sidecars; unique exact expected module names.
- Source and generated-object SHA-256 bindings recorded after compilation and rechecked before and after replay. New hosted objects require new hosted receipts; local object receipts must not be presented as receipts for newly generated bytes.
- Original theorem names, literals, canonical functions, hypotheses, and semantic closure retained without alteration.
- Exact expected axiom-report names and a whitelist of normalized constant names. Normalization should strip only a terminal universe-instantiation suffix, rejecting malformed or unknown names.
- Honest nonzero exit codes, immutable per-attempt logs, no automatic retries, and artifact retention even on failure.
- No acceptance status until every required compile, graph-coverage, type, axiom, hash-binding, and replay phase passes.

No row is marked newly proved by this review. Rows 634 and 640 still need their own completed hosted gates, and these finite components do not by themselves complete H3 or Erdős 1052.
