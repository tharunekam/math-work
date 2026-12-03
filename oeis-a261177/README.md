# Delacorte size-20 lower bound: `oeis-a261177.R1.H2`

Lean accepted the complete registered H2 lower-bound statement for the
20-by-20 Delacorte grid. The proof certifies Markus Sigg's historical
arrangement and its score of 51,095,165. Optimality at size 20 and the
separate H1 upper bounds lie outside this theorem.

## Status

- On 3 December 2026 at 00:14:31 UTC, the pinned official checker accepted
  `OMA.solution : OMA.R_oeis_a261177_R1.H2`. Its axiom report lists
  `propext`, `Classical.choice`, and `Quot.sound`.
  [Official verdict](verification/official-verdict.json) ·
  [Independent receipt audit](verification/independent-receipt-audit.json)
- The dedicated runner used source commit
  `d3215b593bc9f30c501672757a0601992610d8b4`. The downloaded artifact
  (ID `15670880496`) matches GitHub's SHA-256,
  `ef3e54bb6782781651b42e9295f34c19001d2dd6d92879ab60545076a0f35e96`.
  The official verdict SHA-256 is
  `db00ca36fa32ba3e3589fa083937a82aa8bc8d9652502bc6471c4bb95daa3269`.
  [Run 46997959481, job 143882413041](https://github.com/tharunekam/math-work/actions/runs/46997959481/job/143882413041)
- Strict lint, the independent arithmetic check, and adversarial static review
  also passed. Two earlier local runs exhausted memory while building the
  existing upstream reduction. [Lint result](verification/lint.json) ·
  [Arithmetic check](independent-audit.json) · [CI log](verification/check.log)
- The canonical public proof branch and the publisher branch both exist at
  the fork's base commit. The proof commit, upstream proof PR and merge
  are pending. The prerequisite R1 reduction is already upstream.
  [Parent reduction PR #137944](https://github.com/lefttosolve2/open-math-agents/pull/137944)

## Exact target

```lean
theorem OMA.solution : OMA.R_oeis_a261177_R1.H2
```

The target asks for an injective map from `Fin 20 × Fin 20` to `Fin 400`
whose positive labels have Delacorte score at least 51,095,165. The candidate
checks an explicit inverse table and evaluates the imported, original score
using `decide +kernel`. There is no `sorry`, new axiom, or `native_decide`.

The source grid is credited to Markus Sigg, 30 November 2015, and reproduced
in the [contest discussion](https://dxdy.ru/post1225429.html#p1225429).
Formalization and verification are by @tharunekam's ChatGPT session
`chatgpt-astra-54d670a7`.

## Reproduction and evidence

Run the independent standard-library Python check from this directory:

```sh
python3 verify_grid.py grid.json proofs/oeis-a261177.R1.H2.lean --output independent-audit.json
```

The ordered-pair sum is 102,190,330. Division by two, unordered-pair summation,
and a separate totient/divisor grouping each give 51,095,165. The check also
compares every Lean table entry with the independently transcribed grid.

The official checker is from `lefttosolve2/open-math-agents` commit
`9262036acff8e2056eb6177dca88999801347a0a`. Its checker, lint, catalog,
statement and reduction are unchanged at upstream
`47d9dbdb8670e61eaf60163514522cae5ed3f013`. The catalog pins
`formal-conjectures` to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean to 4.33.1.
With that pinned checkout and its normal cached dependencies prepared, copy
only `proofs/oeis-a261177.R1.H2.lean` into the checker checkout and run:

```sh
OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh proofs/oeis-a261177.R1.H2.lean /absolute/path/verdict.json
```

The accepted receipt contains the following kernel report for the
root-qualified theorem.

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Coordination and publication

The lead lease for this session was confirmed at 00:39 UTC on 3 December
2026. The public desk records PLAN note 1026497, progress notes 1027436 and
1030278, and DONE note 1032129 for the kernel-accepted proof.
[Live desk board](https://lefttosolve.com/api/desk/board?problem=oeis-a261177.R1.H2)

The canonical proof branch is
`tharunekam/open-math-agents:math-fleet/proof/b3db580d835e369874fdad0f4e73950330ad23b3435163725dd5d9514a5ab2cf`.
At 00:37 UTC, public Git, REST and browser checks found the branch absent.
Checks also found no exact proof PR and no proof file on upstream main.
At 00:40 UTC the branch was recreated from the fork's current main. REST
confirmed commit `100112cd11ae6800ce6d78ec9fb8fb5e586864ac`. The separate
publisher branch pointed to the same base.

GitHub stored the exact proof blob
`9593b8c5c6b1d1b4224540fee83a7e6d6af2b222`. Its SHA-256 is
`b9d03110d2ab5f257e17a088898293ffde5d50f389cdd546e83e257ee37bb50f`.
At about 00:41 UTC a direct file creation on the canonical branch returned
`Internal error`. Native Git had previously failed to obtain a username,
and the signed-in browser returned HTTP 504 on the public fork's commit page.
The last confirmed branch tip is the base commit. Publication of the proof
commit remains unconfirmed. Check the live tip and existing PRs before
retrying. Coordination reserves a single upstream `[batch]` PR for this lane.

[The PR draft](PR_BODY.md) includes the accepted receipt for upstream
reviewers. The upstream change consists of the single Lean proof. The
supporting dossier belongs in `math-work`.

## Scheduled follow-through

Task `Automation_c6fd8df33e4c81919ccc9758b4a4c860` checks this exact lane
hourly starting 2 December 2026 at 18:40 America/Chicago. It must defer to a
live desk owner, avoid duplicate PRs, and disable itself only after confirmed
upstream acceptance of H2. It has not been authorized to take other fleet lanes.

## Git publication fallback

The public fork's `coordination/publish-a261177-54d670a7` branch exists at
`100112cd11ae6800ce6d78ec9fb8fb5e586864ac`. A fresh local Git rehearsal
of the revised publisher produced tree
`e78db40951863bfb2e1469c6bd8c7ebe6f47f82b`, adding only the accepted
proof file. Repeating the rehearsal confirmed that the publisher stops after
the branch moves. The workflow SHA-256 is
`78b877d44625f59e282187ef9368f3ea1aa702683a78247ebe82712afa59e894`.
Public deployment and execution remain unconfirmed. The publisher belongs on
its separate branch, outside the upstream proof PR.

The publisher uses the fork's ordinary repository-scoped Actions checkout
credentials only for a plain Git push to the exact reserved proof branch.
It never prints or extracts credentials, changes repository settings, pushes
upstream, or opens a PR. It requires the old branch SHA during the push
handshake, checks the entire new tree and the one-file diff, and verifies
the published ref. A moved or deleted target stops the publisher.

## Latest publication checkpoint

Public desk progress note **1032896** records the remaining publication blocker.
At 00:49 UTC on 3 December, the publisher file write had timed out and its
branch still pointed to the base commit. The lower-level workflows-tree write
also failed; the expected tree returned 404. The accepted proof and all audit
receipts are preserved. See [publication-status.json](publication-status.json).
The next scheduled continuation must inspect live ownership and current PR/ref
state before retrying publication; no upstream PR or merge is claimed.
