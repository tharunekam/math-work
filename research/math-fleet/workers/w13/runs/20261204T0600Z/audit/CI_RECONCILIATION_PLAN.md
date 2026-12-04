# Existing PR integration plan

The original proof files remain unchanged. All three new hosted verification jobs are currently in the original-checker step; acceptance remains pending. This document authorizes no extra writes and records no mathematical completion.

At observed main `1628738516e1604b29f22905af0a2a9a092fb75c`, all 24 relevant tree entries match checker pin `0e855529584aeb73a12d11028f40aefcec2613b0`: eleven policy/checker files, eight canonical reduction files, three absent proof paths, `check-proof.yml`, and `oma.sh`. All eight canonical module names remain unique in the full tree. Narrow Git reads supply this evidence; no contents/commits/trees REST polling loop was used.

## Integration shape

For each existing PR, start with the fresh upstream tree and add only its exact existing proof blob at the exact existing path. The result must have a one-line added-file diff against that base. Preserve the existing PR and source branch; no duplicate PR or empty retry commit is needed. Current checker policy differs materially from each original submission head, so this is concrete integration maintenance.

A single-parent rebase onto main matches the upstream fast path. When creating it with Git, preserve the original author header and use the maintainer as committer. The connector `create_commit` schema does not expose author metadata, so a connector-created replacement must not be described as an exact author-preserving rebase.

A connector-only alternative is a merge commit with parents `[original_head, fresh_main]` and the same clean `fresh_main + exact_proof` tree. The original author/date and commit remain in ancestry, and the branch update is a compare-and-swap fast-forward. The upstream check-proof workflow permits this one-file delta; the trusted merger handles its multiple parents through its merge-ref fallback. This preserves history but does not use the single-parent head shortcut.

Both options preserve all source comments, including the explicit `@jleguina` attribution in the Lonely Runner proofs. Every maintenance commit should name the original proof commit and source hash and describe the work as integration maintenance.

## Prerequisite timing

PR176278's direct reduction PR86858 merged on 2026-11-30 at 02:35:20 UTC, before the proof PR opened on December2. PR176270's direct reduction PR86821 merged one second later, also before its proof PR opened on December2. PR133246 opened at 03:01:19 UTC on November30, before the current grandfathering cutoff of 09:35:32 UTC. No filed-early label was observed. Raw GitHub mergeability is unknown, not an established conflict.

## Required final checks

Inspect each original checker receipt and nonce-bound axiom report; refresh family ownership, the maintenance claim, PR state/head, target absence, and policy/dependency identities immediately before the parent writes a ref. A moved head, already-landed target, successful or running upstream check, or new active owner changes the action. Observe the ordinary upstream synchronize check after an authorized update; this private verification cannot substitute for an upstream status.

`CI_RECONCILIATION_PLAN.json` contains exact paths, blobs, original author metadata, proposed tree requests, both commit shapes, and per-ref expected-head leases. All entries are proposals; this agent has performed no remote ref mutation.
