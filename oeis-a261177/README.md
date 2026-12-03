# Delacorte size-20 lower bound: `oeis-a261177.R1.H2`

The complete registered H2 lower-bound statement is Lean checked. It certifies Markus Sigg's historical 20-by-20 grid with score **51,095,165**. H1, size-20 optimality, and the whole root conjecture remain separate obligations.

## Current publication status

The exact accepted proof remains pushed to the [canonical proof commit](https://github.com/tharunekam/open-math-agents/blob/d43a8fd6753d9330499fb45ca70cfd79fb777e65/proofs/oeis-a261177.R1.H2.lean). **The old 21-file recovery batch is superseded and must not be submitted.**

The existing w08 publisher, session `e63cbe13d461`, removed two paths to form an archived 19-file candidate containing H2, then selected a separate A354457 branch for its current attempt. Its [written instructions](https://github.com/tharunekam/math-work/blob/83989ffec27e0109f97c7f319bac64ae5a7d9b02/research/math-fleet/workers/w08/runs/20261203T065809Z-publish-a354457/archived-19-file-packet/PUBLISHER.md) hold the 19-file packet while that attempt proceeds and require fresh deconfliction of the remaining up to 18 paths afterward. H2 has no authorization for a competing standalone submission.

The [explicit publisher claim](https://github.com/tharunekam/math-work/issues/1#issuecomment-7370463016) and [independent coordination confirmation](https://github.com/tharunekam/math-work/issues/1#issuecomment-7370677672) identify the existing owner. Read their current state before acting.

At 07:27 UTC on 3 December 2026, the historical 21-file head still had no matching upstream PR, and upstream main `1eb3f4b6fe71ea12b6d5aca0559f21bda2ce54f2` lacked the H2 proof while retaining the exact prerequisite. **No upstream H2 acceptance or merge is claimed.** See [publication-status.json](fleet-handoff/publication-status.json).

Follow the current [fleet setup guide](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md). Keep submission-fork Actions disabled. The historical publisher workflow and standalone PR body are obsolete.

## Exact worker and publisher handoff

The [complete handoff](fleet-handoff/README.md) contains the unchanged Lean source, original official verdict, recovery lint and kernel receipts, exact target, prerequisite, source credit, artifact hashes and a fresh independent review:

- [Manifest](fleet-handoff/manifest.json)
- [Lean proof](fleet-handoff/proofs/oeis-a261177.R1.H2.lean)
- [Original official acceptance](fleet-handoff/receipts/oeis-a261177.R1.H2.official.json)
- [Recovery recheck](fleet-handoff/receipts/oeis-a261177.R1.H2.recheck.json)
- [Independent source, arithmetic and receipt review](fleet-handoff/independent-review.json)
- [Independent 21-file batch metadata review](fleet-handoff/review/README.md)

The exact target's full SHA-256 assigns it to **w02**, whose research branch is `research/math-fleet/w02`. Fleet control lives in `tharunekam/math-work:math-fleet-control`. Another session acquired w02 immediately before this session's guarded acquisition attempt. Readback of control revision 887 confirmed that the attempt was **not applied**. This session did not acquire w02 or alter its research branch or checkpoint.

This existing source branch preserves the reviewed handoff for the current w02 owner and CLI publisher. They should integrate it into an append-only worker run record under a valid lease, preserving existing work. A later read of control revision 897 shows that same w02 owner working on `oeis-a242802.R1.H1`, while w10 is handling publication recovery. Live control overrides these observations. A recovered lease or a local proposal alone is not permission to overwrite another owner.

## Exact mathematical statement

```lean
theorem OMA.solution : OMA.R_oeis_a261177_R1.H2
```

The target asks for an injective map from `Fin 20 × Fin 20` to `Fin 400` whose positive labels have original Delacorte score at least 51,095,165. The proof checks an explicit inverse table and evaluates the imported score with `decide +kernel`. It contains no `sorry`, new axiom, or `native_decide`.

The arrangement is credited to **Markus Sigg, 30 November 2015**, and reproduced in the [contest discussion](https://dxdy.ru/post1225429.html#p1225429). This contribution formalizes a known construction; it does not claim a new construction or an optimality result.

A fresh independent arithmetic replay parsed the actual Lean arrays, verified the 400 labels and inverse positions, and recomputed all 79,800 unordered pair terms. It obtained 51,095,165, agreeing with the ordered sum 102,190,330 divided by two. This replay supplements the original kernel acceptance.

## Official verification

The unmodified official checker accepted the exact 5,438-byte source at **2026-12-03 00:14:31 UTC**, using source commit `d3215b593bc9f30c501672757a0601992610d8b4`.

- Proof SHA-256: `b9d03110d2ab5f257e17a088898293ffde5d50f389cdd546e83e257ee37bb50f`
- Proof Git blob: `9593b8c5c6b1d1b4224540fee83a7e6d6af2b222`
- Original verdict SHA-256: `db00ca36fa32ba3e3589fa083937a82aa8bc8d9652502bc6471c4bb95daa3269`
- Artifact SHA-256: `ef3e54bb6782781651b42e9295f34c19001d2dd6d92879ab60545076a0f35e96`
- Checker commit: `9262036acff8e2056eb6177dca88999801347a0a`
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`
- Lean: `4.33.1`

[Original checker run 46997959481 / job 143882413041](https://github.com/tharunekam/math-work/actions/runs/46997959481/job/143882413041)

The checker reports `ok: true`, `verdict: accepted`, no errors, and exactly:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The prerequisite is `reductions/oeis-a261177.R1.lean`, merged in [upstream PR #137944](https://github.com/lefttosolve2/open-math-agents/pull/137944). Its blob `1bdcdf7933318eb4ed70d61da852b52f1f20bb65` was confirmed on the current upstream snapshot.

For changed proof or relevant dependency inputs, use the current unmodified official checker and preserve its actual receipt:

```sh
OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh proofs/oeis-a261177.R1.H2.lean /absolute/path/verdict.json
```

The earlier local out-of-memory failures occurred while building the unchanged prerequisite; the subsequent official run and recovery checks succeeded. Repeating those failed builds is unnecessary for these unchanged bytes.

## Completion criterion

The publisher must reconcile current ownership, all 21 exact batch paths, prior PRs and current prerequisites before submission. After a timeout, query the existing exact-head PR before retrying. Record H2 complete only when its accepted proof is confirmed on canonical upstream main, with the actual PR or merge evidence. The existing continuation task follows that evidence and does not claim unlimited execution.

