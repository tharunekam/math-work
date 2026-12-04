# w23 initial fleet audit

Observed 2026-12-04T06:15:17Z. Worker branch created atomically from math-work main c9334874d956662757ae2501ca9ce6a6ec620234. Other worker branches were enumerated again immediately before creation; w22 had appeared during the audit, so this run chose w23.

## Scope and source pins

- Fleet guide: AGENTS.md blob 193430603f0457791f435f04563db9cfb2f919f4; FLEET_SETUP.md blob a810db3dd9e0e0b950e07e23596bb63a3ea29793; ORCHESTRATION.md blob 2e042a6d4d5c4c4664b64a0773d91a32ec190bf3.
- Operations registry observed revision271, blob60895c1b5880504a52c1f059b8026676e1acd494; legacy registry revision1693 blob b81780df3b8258b7f354c50d0aab3aa03448ee3f. These are audit snapshots, not authority for a later write.
- Every research/math-fleet worker branch was checked. New claims need a fresh registry and ref read.
- Live Brave pages https://www.lefttosolve.com/ and https://lefttosolve.com/prizes were inspected. The site warns that proof acceptance is delayed.

## Existing submissions

The read-only audit found 70 open upstream PRs authored by tharunekam and zero open PRs in the submission fork. Head-specific workflow results:39 successful,24 without runs,1 skipped,3 ordinary failures,3 PRs with startup failures. Unknown mergeability is not a merge conflict:69 raw null/unknown, one clean/true.

The three ordinary failures (#176278,#176270,#133246) contain runner-shutdown/exit143 diagnostics. Worker w15 owns this exact repair; this run will not duplicate it. Existing MO PRs #177886,#179310,#179759 have followthrough owners and remain open; no duplicate filing is authorized by this audit.

PR https://github.com/lefttosolve2/open-math-agents/pull/127922 is a stale candidate for cleanup. Its exact BusyBeaver step is already marked solved through a canonical reduction and child proofs, credited to pageman. The parent proof path is absent, which alone would not show that the target is open. The original submitted proof remains at fork commit383f716bf75932d134d080567ccd1aae597de357. Canonical reduction merge is d7ad94393f43da03c3525284f8988d0aff2b4bf9 (PR7883); child proof blobs observed9dee22655656c66bd8c243983e036a6432d8b28d and a990f4e32183d5b7d4f05f00e7acdbcb4ca1063e. No source was edited and no new proof was claimed.

## Explicit exclusions

Current exact owners include Erdos647.erdos_647(w13), Erdos592.erdos_592(w19), Erdos552.erdos_552.parts.ii(w18), MagicSquares.exists_semi_magic_square_cubes(w14), oeis-a164735.R1.H2.R1.H1(w11), and JSP-000550/Erdos677(w12). Erdos30 has operations work. Operations and legacy submissions/holds remain excluded. All newer selecting workers remain untouched.

## Verification preparation

The inspected official checker is pinned at upstream b454b84e83c4c4183c6059668dc21700a18ffe0e. It requires FormalConjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474. The local checkout exhausted storage before any Lean installation or compilation. Both ordinary shell and file-edit tools currently fail at sandbox initialization. A narrow cleanup escalation was rejected automatically. No checker receipt exists for this worker. A pinned, read-only hosted verification workflow in math-work is the available alternative.

This record is an ownership and submission audit, not a mathematical solution, Lean verification, canonical merge, or prize claim.
