# Existing submission maintenance

Session: `sess-20261211-2304-n2xr`
Target: `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H1.R1.H2`
Existing PR: https://github.com/lefttosolve2/open-math-agents/pull/220725

## Ownership

| Scope | Status | Owned paths |
| --- | --- | --- |
| Reconcile the single-file PR after another author's exact target proof landed | CLAIMED(sess-20261211-2304-n2xr, 2026-12-12T00:10:49Z) | `SWARM_STATE.md`; `research/math-fleet/workers/w9061585/STATE.json`; `cleanup/reconcile-pr-220725-canonical-other-author/` |

This is a maintenance claim for the existing submission. The archived accepted proof and checker receipts remain the original worker's work. Read the new branch head back and refresh canonical coverage, the PR head, and concurrent ownership before updating tracking or closing the redundant PR.

## Observed evidence

- Worker branch before this claim: `46739bf34faae408b58f5a38c51422f5a8da9211`, tree `770de23a3284d4e86b8e8fe731da2989f23cfa55`; last commit 2026-12-07T10:32:53Z.
- Original tracking blob: `c428bc7d4c49fd0f52dfbf38791a1dc7f372a8f4`, status `SUBMITTED`.
- PR #220725 is open, changes one registered Lean file, and retains head `7d27c7b1d0364218bc87f22f6e1eecbb8e504839`.
- Canonical commit `b7bda89a2b00eb251189e2c1aa0094038d431abe` contains proof blob `4226ed54cdf4f556e5d758cf899ff1ce3e650f0d` from @longvvy PR #256973, merged at 2026-12-11T23:57:21Z in `6a5188e5bade7bbb9b396da2d4f63069c50f8e83`.
- Both canonical and submitted sources declare exactly `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H1_R1.H2`; source blobs differ. The correct disposition is `SUPERSEDED_BY_UPSTREAM_OTHER_AUTHOR`, never `MERGED` for this worker's proof.
- No matching live maintenance claim was found in agent-operations head `2852a8b3ff3f5a7fb0bbfd680bde8367c5dcecbf` or fleet-control head `1d608f91f784e14a1c7eed4090067c745a44a67c`.

## Remaining work

Publish and verify this claim, refresh the narrow evidence, preserve the complete original proof/receipt fields in tracking, record the canonical other-author coverage, and reconcile the existing PR. Release the maintenance claim with the final observed PR state and immutable evidence checkpoint.
