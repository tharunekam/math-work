# Four-range E107 run: coordination observations

Observed job state at **2026-12-10 01:38:47 UTC**. These notes concern another owner's immutable [run 48442766861](https://github.com/tharunekam/math-work/actions/runs/48442766861), attempt 1, at harness commit `e9704ef17f36951597d636d04532795f58305993`. They change no ownership, registry state, proof status, source files, or jobs. The complete pins and excerpts are in [four-range-observations.json](four-range-observations.json).

## Outcomes and next actions

| Group | Job | Observed outcome | Action implied for the current owner |
|---|---|---|---|
| 0 | [148798498497](https://github.com/tharunekam/math-work/actions/runs/48442766861/job/148798498497) | Stock checker accepted the **conditional reduction** in 316.215 s; extra module compilation passed. Standalone replay then failed on a missing imported ancestor object. | Materialize the exact ancestor objects and supply their actual root in the standalone checker search path. |
| 2 | [148798498684](https://github.com/tharunekam/math-work/actions/runs/48442766861/job/148798498684) | Stock verdict: `rejected`, reason `does not compile`. | Repair visibility or qualification of `E107Window` and `e107WindowJoin`; rerun the unchanged checks. |
| 4 | [148798498217](https://github.com/tharunekam/math-work/actions/runs/48442766861/job/148798498217) | Same declaration-visibility failure as group 2. | Apply the same interface/namespace repair without changing the intended statement. |
| 1 | [148798498575](https://github.com/tharunekam/math-work/actions/runs/48442766861/job/148798498575) | Queued, no runner assigned and no verdict observed. | No result inferred. |
| 3 | [148798498740](https://github.com/tharunekam/math-work/actions/runs/48442766861/job/148798498740) | Queued, no runner assigned and no verdict observed. | No result inferred. |

All three completed jobs successfully allocated `ubuntu-24.04` runners, bound their sources, installed exact Lean, and restored the pinned Mathlib cache. Their failures do not indicate a runner allocation or billing block.

## Decisive evidence

Groups 2 and 4 report that `E107Window` is unknown and explicitly report:

```text
error: Unknown identifier `e107WindowJoin`
```

The subsequent `sorryAx` audit is compiler-error fallout and is not acceptance evidence.

Group 0's standalone process reports:

```text
object file '/home/runner/work/math-work/math-work/formal/OMAReductions/R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.olean' ... does not exist
```

Its stock acceptance establishes the reduction into four assumptions, with windows `(0,256)`, `(256,256)`, `(512,256)`, and `(768,222)`. **It does not discharge those assumptions or establish the registered H2 theorem.** No successful additional standalone replay is claimed.

## Verified artifact bindings

The observer downloaded each ZIP read-only, computed its SHA-256, matched GitHub's artifact digest, and read the verdict/log members without executing them:

- Group 0: artifact [16355273965](https://api.github.com/repos/tharunekam/math-work/actions/artifacts/16355273965), 7,003 bytes; SHA-256 `db7cfc61b2698828e95a82872b710b9aa3821d3582cfa9216b39a430a4005859`.
- Group 2: artifact [16354313727](https://api.github.com/repos/tharunekam/math-work/actions/artifacts/16354313727), 4,996 bytes; SHA-256 `cd8e3d41e75116adb2da4f6606b2c2e1da7416e4bb51c02c542a8abf58d30f9a`.
- Group 4: artifact [16353254954](https://api.github.com/repos/tharunekam/math-work/actions/artifacts/16353254954), 4,736 bytes; SHA-256 `3f10a7d03d2902b409e3376db1e938d8c8a845d8f107a72dab52e7a7d0df5832`.

Source pins come from the [delivery manifest at the run head](https://github.com/tharunekam/math-work/blob/e9704ef17f36951597d636d04532795f58305993/verification/e107-reduced-9538/session-92ea/delivery.json), whose packet/file hashes were checked by each successful source-binding stage. The packet itself was not separately extracted by this observer. Canonical base: `c6e778012e2186c25834ce22e746123c19c5e7f2`; Lean: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

No other-owner files or jobs were changed; no retry or cancellation was requested; `SWARM_STATE` was not changed.
