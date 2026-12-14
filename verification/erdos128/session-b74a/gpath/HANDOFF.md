# Completed original GPath checker semantics

Session: `sess-20261214-0559-b74a`.
Status: **PROVED and RELEASED** for `gpath_capacity_sound_b74a`, `gpath_cell_sound_b74a`, and `gpath_cover_sound_b74a`.

All generic support scopes are complete. The immutable mathematical source checkpoint is
`1d645b93d9061ecfe32f95f7e13b3a0501b02bda`. Use the six files under
`lemmas/E128SessionB74a/GPath/` with the byte-identical original kernel at
`verification/erdos128/session-b74a/gpath/kernel/GPathKernel.lean`.
The exact staging and import paths are recorded in `hosted/accepted/raw/source-bindings.json`.

## Interface and mathematical content

The original GPathKernel definitions, integer certificate predicates, graph edges,
and cover constructors are unchanged. The package proves 49 public helper theorems.

- `checked_capacity_sound`: an original successful `checkCap`, nonnegative weights,
  and the original row inequalities imply nonnegativity of the target real form.
- `checked_cell_sound`: an original successful `check` under those assumptions
  constructs a nonnegative coordinatewise dominated weighting with exact half mass,
  the original Extreme property, and ordered graph energy at most mass squared / 25.
- `cover_sound`: induction over the unchanged `GPathKernel.Cover rows` supplies
  the same witness for every nonnegative weighting satisfying those rows.

The main interface is:

```lean
theorem E128SessionB74a.GPath.cover_sound
    (rows : List GPathKernel.Row) (hc : GPathKernel.Cover rows)
    (w : E128SessionB74a.GPath.W) (hw : ∀ i, 0 ≤ w i)
    (hr : E128SessionB74a.GPath.RowsHold rows w) :
    E128SessionB74a.GPath.Good w
```

`Good` uses the exact original twenty-edge graph and ordered energy convention.
The coefficient bridge accounts for the two orientations of every off-diagonal
quadratic coefficient: `twiceEnergy` evaluates to twice the ordered half energy.
Positive certificate weights yield an action below the weighted average, and
cover induction handles both signs of every split row.

## Actual strict and independent kernel acceptance

Hosted run [49230379734](https://github.com/tharunekam/math-work/actions/runs/49230379734),
attempt 1, job 151452670608 succeeded at workflow commit
`bacea6f4f87511bdbf8657946da93e752fb16d13`.

- Exact Lean 4.33.1 / compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- All thirteen kernel, proof and literal-guard source modules strictly compiled
  with `lake env lean --trust=0 -DwarningAsError=true -o <object> <source>`.
- All six independently expanded literal guards passed. Their 106 reports
  (51 in the final combined guard) contain exactly the required declaration
  names and use only `propext`, `Classical.choice`, and `Quot.sound`.
- `lake env leanchecker -v --fresh E128CoverGuard` exited 0 in
  104.57262464999997 seconds, with no timeout and empty stderr. Reported peak
  resident set size was 1,763,232 KiB.
- All thirteen source and object bindings were unchanged before/after replay;
  every object also matches its earlier local reference.

## Durable evidence and prior failure

`hosted/accepted/artifact.zip` is the original 149,060-byte artifact 16724741921:
SHA-256 `38d4d28bdb60444b265f0a1b008d0eb7131203e4dba4b79e573663cd63201d4b`,
Git blob `48f57f5422cd09568e68d8fc1da5cc26902d6049`.
All 233 original UTF-8 members are preserved byte-for-byte under
`hosted/accepted/raw/`, along with the exporter manifest, full transport log,
root independent review, and an independent second-agent recovery review.
The native objects are bound by hashes in the original receipt; they were not
included in this original archive.

Both reviewers independently decoded every indexed base64 chunk and reproduced
all bytes, SHA-256 digests and Git blob identities. Export run 49232685372,
job 151460103545 performed no Lean rerun or repository mutation. The local
executor was offline during recovery, and no unavailable local command is claimed.

The earlier local fresh attempt remains a genuine failed process result:
exit -9 after 103.9840943813324 seconds, no timeout and no diagnostic streams.
It is preserved under original blob `f99817b27c16ee5bb262051e03ef241221955ed5`.
The hosted archive's `prior-local-failed-replay.json` contains that historical
receipt; the successful `git show` retrieval command is separately retained
in `commands.json`. These two exits are never conflated.

## Handoff to the active donor owner

Session `sess-20261214-0559-941d` retains the original Fin11 donor, 727-leaf
certificate/reflection and fourteen-container application. It may reuse this
complete support package immediately. No unfinished claim remains with b74a
on the Erdős 128 branch. All Fin10, D0, D2 and other peer ownership is preserved.

Still required by the donor owner: produce the original concrete `Cover`,
prove the original domain rows and bridge the resulting witness into the
registered donor/endpoint, then run its exact full verification gate.
This generic helper package alone is not a concrete donor, registered H2/root
solution, new upstream submission or leaderboard result.

Original W9061605 kernel, W9061604 certificate/search, W160 transport,
W17 rounding and graph-author credits are preserved.
