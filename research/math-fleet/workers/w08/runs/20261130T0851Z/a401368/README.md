# A401368 H1: explicit finite source and request evidence

This package preserves the certificate for `oeis-a401368.R1.H1` in `tharunekam/open-math-agents`. It follows the small three-file W5 request push. It appends evidence beneath `research/math-fleet/workers/w08/runs/20261130T0851Z/a401368/` and updates the worker state with the actual request/run identity and archive location. It does not change the stable driver, request, workflow, or proof branch, so it creates no additional verification request.

## Exact finite result

For every natural `n ≤ 300` with `2 < n`, the certificate supplies natural numbers `p,q` with `p + q = 2*n`, where `p` is prime with at least one prime neighbor at distance 2, and `q` is prime with at least one prime neighbor at distance 4. Both allowed directions use the original natural-number expressions. No pair-ordering constraint is introduced.

There are exactly 298 witness pairs for `n = 3, …, 300`. The direct author search uses trial-division primality and ascending `p`, with `q = 2*n - p`. Its complete bounds are `p,q ≤ 600` and neighboring values at most 604. A separate reviewer used an Eratosthenes sieve and additive convolution, reconstructing a valid pair for every case with 293 different choices. The reviewer checked the author's complete source and expanded statement guard as well as every pair and selected prime neighbor. All four neighbor-direction combinations occur in the author's certificate; four pairs have `p > q`, and two have `q < 4`.

The Lean candidate unfolds only the predicate definitions and supplies 298 literal branches discharged with ordinary `norm_num`. It uses no resource options and does not invoke either imported `main` theorem. The parent source's existing placeholder must remain absent from the candidate's actual transitive axiom closure; only the later hosted audit can establish that acceptance evidence.

The original static lint and independent source/request reviews passed. Actual hosted proof, guard and axiom acceptance are not claimed by this preparation package. Credit for the existing reduction and recorded finite assertion belongs to @dogaozden; the statement attributes the conjecture to Ali Ashter. H2 and the unbounded parent remain separate, and no mathematical-novelty claim is made.

## Immutable source identities

- Statement/reduction source pin: `0359fcdc807047ee0eda3b5c83418506e3ac8874`.
- Proof source S: `8f56d37fb1fc16fc2dbe2923e6219d9d353e0f51`.
- Proof parent: `bc36826e698b4eb23ce8a01abaa1c96b6df24acf`.
- Proof path: `proofs/oeis-a401368.R1.H1.lean`.
- Proof Git blob: `65842044b6b04ae5b98dfe4f039916416050104d`.
- Proof SHA-256: `c09a4265ff4ed9dc39c45f1d6574b30f527818a9354386fbe85b26e86a9fba49`.
- Request SHA-256: `7a03ad173d58fab0a84e6615f323fe47c703794b02d171a72d779fadbaa80687`.
- Verification key: `ab5aea77368948a9e1114eef7d997b1853ee7c503c45cb2ee84c5df6254f3c3c`.
- Small-request base E3: `8a61224012a395e2326bef7b115d1c46b409317c`.

The authenticated main refresh shows that the newer proof parent adds only research archive files; the exact target, source, checker and policies remain unchanged. `WORKFLOW_PUBLICATION.json` binds actual W5 `bbc8e3dd6fee1943beafac7c012c5c3ab2849ab6` and [run 46416465412](https://github.com/tharunekam/open-math-agents/actions/runs/46416465412). The controller observed that exact-head run completed successfully at 12:16:04 UTC, attempt 1, job `141840316491`. Actual artifact and independent review remain pending for this new result. Those identities are separate from proof S and from any later evidence-checkpoint commit.

## Preserved records

Original preparation and review files are included byte for byte. Some earlier snapshots deliberately leave proof S or W5 unset because they preceded publication; later source/readback/request/workflow records add those identities without rewriting history. Worker-state files describe their recorded checkpoints, not a newly queried live CONTROL state.

The prior A267861 and A275656 workflows were reported completed successfully at 12:09:49 UTC. The controller subsequently reported that both authentic artifact audits passed, including exact source/request/guard bytes, unchanged pins, all four zero exit codes and only the three permitted axioms. Their independent actual-artifact reviews remain underway. They remain separately represented in worker state and are not recorded as accepted by the repository here. Their previous proof and request bytes are preserved by their earlier checkpoints.

`PUBLICATION_ALLOWLIST.json` gives each archived input and the single stable worker-state update, excluding only its own self-referential entry. Local `ASSEMBLY.json` binds the final content-entries bytes. The controller must confirm the current parent and unused archive prefix before publication. The PR description is a preparation template with explicit actual-runtime placeholders; it must be filled from genuine accepted evidence before use.
