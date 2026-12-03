# A267861 H1: bounded fresh-read result

**Status at 2026-11-30 10:41:44 UTC: admission and prior-proof reconciliation remain incomplete because the necessary source/history reads are throttled. No ownership or proof development is authorized by this note.**

## Freshly established

The main ref still points to `a2e84e16313577c6f3c368337a65aff55477d991`. This is the same immutable commit covered by the cached complete main inventory and authenticated bounded comparison chain in the earlier reconciliation. Consequently, there is no new main delta to scan: its exact/parent proof-path absence, lack of descendant reductions, and unchanged admission-data observations remain applicable to this fresh main observation.

An all-state same-repository PR search for `A267861`, with a 100-result bound, returned zero results. This reports the indexed search outcome; it does not replace review of an existing proof or establish that every historical discussion is absent.

The exact R1 bytes remain pinned by Git blob `4d38beda0ec0541fc844319e9b2cdffd5c7787d3` and SHA-256 `adb12553185ecc5a58c04a81c7f602fe802589abeadcee2b06c54a3cbc855552`. They were read from the verified cache, not refetched through an alternate endpoint. The existing reduction credits **@prathameshnium**, and its packed-table verification claim is prior work that must be credited and reconciled before generating another certificate.

## Requests that did not yield evidence

The same-repository reduction-file commit-history request returned HTTP 429 with a heavy-server-load error. After a cooldown, the one permitted contents request for `statements/oeis-a267861.lean` at the immutable main commit returned HTTP 429 with a queue-timeout error at 10:41:44 UTC. No further file retries or raw/blob alternatives were attempted. CONTROL contents were not requested after the controller reported that endpoint throttled.

The expected parent-statement blob is `538ae6dfd9aeca1d9673fa40b5088e7de5a2a5b8`. Its literal bytes remain unavailable. This review therefore cannot inspect that file for a packed table, helper theorem, additional provenance, or changed interpretation of the parent statement. Current A267861 ownership, assignment overrides, and accepted/pending control records also remain unobserved.

## Reconciliation and remaining work

The available R1 file contains an assertion of prior finite kernel verification, but no corresponding proof term, table, or provenance pointer. Its only theorem composes assumed H1 and H2; it does not establish H1. No concrete exact-H1 certificate has been identified in the inspected evidence. This is an unresolved provenance question, not a finding that the earlier claim is false.

After normal access resumes, the next bounded reads are the missing parent statement, the reduction's introducing history/associated PR or artifact, and fresh CONTROL plus the canonical proof head. Additional exact-target PR searches can narrow the existing zero-result family search. If a prior certificate is found, inspect its source and exact-type/axiom evidence before reusing it; preserve its attribution. A separate current admission result is still required before any target claim.

Full sanitized request bindings and the 429 results are in `FRESH_RETRIEVAL_BINDINGS.json`. `FINDINGS.md`, `FINDINGS.json`, `LOCAL_TREE_EVIDENCE.json`, and `REDUCTION.lean` preserve the earlier local-only evidence unchanged. No new witness table, Lean source, remote write, or CONTROL mutation was made.
