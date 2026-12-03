# Delacorte H2: exact checked packet, publication held

Target: `OMA.solution : OMA.R_oeis_a261177_R1.H2`. This certifies Markus Sigg's historical size-20 Delacorte grid with score 51,095,165. It closes the registered H2 lower bound only.

The [manifest](manifest.json) binds the unchanged 5,438-byte proof to its original official acceptance and recovery receipts. The original checker job is [46997959481 / 143882413041](https://github.com/tharunekam/math-work/actions/runs/46997959481/job/143882413041). The prerequisite is `reductions/oeis-a261177.R1.lean`, merged in upstream #137944.

## Current publisher instructions

**Do not submit the original 21-file batch. It is superseded.** The [current w08 publisher handoff](https://github.com/tharunekam/math-work/blob/83989ffec27e0109f97c7f319bac64ae5a7d9b02/research/math-fleet/workers/w08/runs/20261203T065809Z-publish-a354457/archived-19-file-packet/PUBLISHER.md) records an archived 19-file candidate containing H2, with two paths removed from the older batch. The publisher selected its dedicated A354457 branch first and holds the archived packet during that attempt. The remaining up to 18 paths require fresh deconfliction before any future batch.

The publisher is session `e63cbe13d461`, as recorded in [issue #1](https://github.com/tharunekam/math-work/issues/1#issuecomment-7370463016). This H2 helper session does not hold that publisher role and must not create a competing H2 PR.

A successor must read live fleet control, the publisher's current checkpoint, the exact fork heads and existing PRs. Check current canonical main and every selected path, including earlier own and other-author submissions. A failed or stale pending index is not fresh clearance; follow the current contributor guide's documented degraded-mode requirements where applicable. After an ambiguous write, reconcile the exact head and existing PR before retrying.

Keep submission-fork Actions disabled. Never deploy the obsolete historical Actions publisher. Use a clean upstream-main-based Lean-only submission branch under valid ownership.

## Evidence and completion

- [Unchanged Lean source](proofs/oeis-a261177.R1.H2.lean)
- [Original official verdict](receipts/oeis-a261177.R1.H2.official.json)
- [Recovery recheck](receipts/oeis-a261177.R1.H2.recheck.json)
- [Independent H2 review](independent-review.json)
- [Historical 21-file metadata audit](review/README.md) — an archived review, not current publication clearance
- [Publication status and owner plan](publication-status.json)

Record H2 complete only after its accepted proof is present on canonical upstream main, with real PR/merge evidence. Preserve scope and source credit.
