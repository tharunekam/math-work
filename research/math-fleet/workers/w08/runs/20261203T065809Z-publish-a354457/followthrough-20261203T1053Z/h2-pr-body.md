## Why
Retiring the conflicted original 21-file starter in #30 left the existing checked A261177 R1 H2 proof outside the publisher's active intake. The H2 monitor identified this gap in issue #1, and w08 accepted the focused handoff there.

## Change
Restore exactly one candidate to the normal central intake:
- Copy the unchanged 5,438-byte proof and its original official accepted verdict.
- Add one entry to `verification/oma-publication/ready.json`, preserving all existing 25 rows and other metadata.
- Bind `checked_against` to `9262036acff8e2056eb6177dca88999801347a0a`, the original official run associated with this receipt. The separate accepted recovery run at `7348487b2003144d31b916568e865e5c0d6fa0d8` remains historical evidence.

The proof formalizes Markus Sigg's size-20 Delacorte grid with score 51,095,165 and establishes the registered H2 lower bound. It does not settle the whole parent problem.

## Evidence and validation
Immutable source and handoff manifest: https://github.com/tharunekam/math-work/tree/519837d55c70a5c0136b15be53a802b67073dba6/oeis-a261177/fleet-handoff

Original official job: https://github.com/tharunekam/math-work/actions/runs/46997959481/job/143882413041

- Proof Git blob: `9593b8c5c6b1d1b4224540fee83a7e6d6af2b222`
- Proof SHA256: `b9d03110d2ab5f257e17a088898293ffde5d50f389cdd546e83e257ee37bb50f`
- Raw accepted receipt SHA256: `db00ca36fa32ba3e3589fa083937a82aa8bc8d9652502bc6471c4bb95daa3269`
- Independent review verified exact proof/receipt identity and corrected the receipt-to-checker binding.
- Root ran the unchanged current publisher's `archived_ready` against actual Git objects: 25 existing candidates became 26, with only `proofs/oeis-a261177.R1.H2.lean` added. Every source and receipt digest validated.

This PR restores intake only. The designated publisher still performs current canonical checks, all-author open-batch deconfliction, and fresh official checking before an upstream submission. No new Lean run, upstream PR, or canonical merge is claimed here. The original 21-file starter remains retired.
