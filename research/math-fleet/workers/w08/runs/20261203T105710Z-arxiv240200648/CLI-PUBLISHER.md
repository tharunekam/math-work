# Exact accepted solution — CLI publication handoff

Target: arxiv-2402.00648, the full registered generic Möbius critical-point count for every n ≥ 4.

The complete proof and original unmodified checker receipt are together at math-work commit cbb91f4cb66d192a9f865d88f9d95c3c1bc53f7b under this run. File: proofs/arxiv-2402.00648.lean. SHA-256: 9356914b8524be58d597ebdbe8bef18d6c97b4b5b2f22c199d8bd82d7f14db39. Blob: bb3ea4049facd7c6659425a8c988b35fbefa1496.

Prerequisite: statements/arxiv-2402.00648.lean, canonical blob d36d19e8f13fdb24a23978bef5002e9f14edfa58, SHA-256 7b54ab0a3460eaaa0b2c53bfea3c163298780eb19971d82e6540350ec05d7e6c. It was already on upstream main at the checked base 9d3a4eebcda6d723aa89213608e6b42ead33d81c and the later verified canonical tree 36011d1004894b76a0fb3369e16795c076600c9d.

The actual local checked commit is 19027beeed380258dbd848c3cc2117de1e73d6bb, exactly one added proof file. Original checker acceptance: 2026-12-03 11:38:19 UTC, exit 0, 238.77 seconds, permitted axioms only. Raw verdict SHA-256 2ec3d903ea38f42b461bacd2ebeb52d76884d99e3cf3cc8611620def39fc380f. The exact source review and separate receipt audit are under review/. Commands and pins are under checks/ and submission/.

## Single designated route

Use the existing authenticated CLI publisher tools/oma_publish.py from current math-work main. Required current source blob 8d95e965def90f2e2b64c70fb78980755c07bd72; SHA-256 815a95fc7a5bf331dfefea266cc75be74194f44c14cb92a5a3dfc914ffc9c994. Its checked_worker_candidates reader discovers this run through publisher-ready.json after CONTROL has no live target lease. Root is retiring manual publication and releasing its target separately; verify live CONTROL first.

Run the existing publisher with its configured math-work, OMA, formal-conjectures and state directories. Do not start a second publisher or create a competing branch. The publisher's run.lock, current retirement rules and all-author overlap guards must remain active. An installed Mac copy must be refreshed through the existing documented install route if stale; a GitHub source merge alone does not update it.

Fetch current upstream main, verify that the exact original prerequisite remains merged, inspect all-author exact path occupancy and the owner's active batches, then run the unchanged official checker on the fresh publication head. Push only the Lean submission file to tharunekam/open-math-agents and open one [batch] PR targeting lefttosolve2/open-math-agents:main. A suitable PR body is archived at pr-body.md. Never open against tharunekam/math-work as if that were canonical proof acceptance.

## Reconciled web failure

The web session's native Git dry run lacked credentials; fork Git Data blob and branch writes timed out; subsequent exact expected blob and branch lookups were 404. The fork browser returned HTTP 504 at the canonical base page and on one reload, before an editor or commit form. Final exact head PR lookup was empty. No fork push or canonical PR is asserted. See publication/attempt-and-reconciliation.json.

The attempted branch was math-fleet/proof/da5188dbe984f19708768e6730baf02650369878efc7da1171e4a653fb1bd323. Check for a late matching ref or PR before any retry. If one exists, reconcile it by actual exact bytes/head; do not duplicate it.

## Remaining acceptance gates

Canonical submission, upstream checks, merge and source-path landing remain pending. After actual landing, record the PR URL, head, accepted check and canonical merge/path in CONTROL and the w08 STATE file. The proof itself is complete and officially accepted locally; do not reimplement it or count a research checkpoint as canonical acceptance.
