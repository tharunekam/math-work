# A267861 H1: cached prior-proof reconciliation

**Conclusion:** no concrete certificate for this exact H1 has been identified in the available cache. The reduction contains a claim of prior kernel verification, without an accompanying proof or provenance pointer. The claim remains unresolved; local absence does not establish that no prior proof exists.

This is local-only research during the GitHub read cooldown. Every Git read disabled lazy fetching. No remote call, target claim, new witness certificate, or Lean proof was made.

## Exact source and what the comment establishes

The cached reduction is `reductions/oeis-a267861.R1.lean`, Git blob `4d38beda0ec0541fc844319e9b2cdffd5c7787d3`, SHA-256 `adb12553185ecc5a58c04a81c7f602fe802589abeadcee2b06c54a3cbc855552`, 1,169 bytes. Its exact bytes are preserved as `REDUCTION.lean` beside this note.

Its H1 is:

```lean
∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
  ∃ t u v w x y z : ℕ,
    t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧
      n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 +
        3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4
```

The introductory comment says H1 was “proved in the Lean kernel from a packed witness table (one `decide` per `n`).” It names no table file, proof declaration, commit, pull request, run, or artifact. The file defines H1 and H2, then proves only `H1 → H2 →` the parent statement. That composition theorem consumes H1 as an assumption; it is not a proof of H1. No packed table or H1 proof term appears in this reduction.

The parent statement's tree identity is `statements/oeis-a267861.lean`, Git blob `538ae6dfd9aeca1d9673fa40b5088e7de5a2a5b8`. **Its bytes are not materialized in the local partial clone or other searchable workspace text.** Both `git --no-lazy-fetch show HEAD:statements/oeis-a267861.lean` and the direct object lookup fail locally. Therefore this review does not claim to have inspected the parent statement or ruled out relevant material inside it.

## What the cached inventory does establish

The complete main tree at `8f25765fb90e6a449159638d3082a1cd62b03583` contains only the parent statement and this R1 reduction for the A267861 family. There is no `proofs/oeis-a267861.R1.H1.lean`, no `proofs/oeis-a267861.lean`, and no descendant reduction at that revision. The two other locally available branch trees, the old control snapshot and old w01 snapshot, contain the same parent statement blob and no exact-target proof artifact.

Previously authenticated comparison data carries main from `8f25765...` through `b93a7be...` to `a2e84e16313577c6f3c368337a65aff55477d991`. Its complete lists of 142 and 245 changed filenames contain no A267861 family change. This extends the same path inventory through that cached main snapshot, observed in the separate admission work at 2026-11-30 10:08:53 UTC. It is not a fresh remote availability observation.

A workspace text search for the target and the packed-table wording finds only the copied reduction and our earlier shortlist, source manifest, admission snapshot, arithmetic diagnostic, and freshness note. The earlier diagnostic explicitly records `full_witness_certificate_saved: false`, `lean_proof_authored: false`, and `kernel_checked: false`. Its coverage computation is not the claimed Lean certificate. The clone is shallow, so its boundary-only file log does not identify the original reduction authoring commit or its associated discussion.

## Exact next reads after the cooldown

1. Pin current main and fetch the literal parent statement and R1 reduction. First resolve the missing statement bytes; compare both source identities and the exact H1 against the above. Confirm compatibility with the intended official-checker prerequisite snapshot.
2. Refresh the exact/parent proof paths and descendant reductions using bounded deltas from cached main. Check the target's admission annotations and current CONTROL record, including accepted evidence, pending verification/publication, assignment overrides, and existing ownership.
3. Search all-state **same-repository** pull requests for `A267861`, `oeis-a267861`, the exact H1, and its canonical proof head. Inspect relevant PR files and linked runs/artifacts, especially any reduction-submission discussion that may contain the packed table.
4. If those searches do not locate it, inspect same-repository history for the reduction's introducing commit and any associated PR or file revision. A prior proof can be reused only after locating concrete source and its exact-target verification evidence. Treat the comment alone as an unverified lead.

The canonical target SHA-256 is `c030c1e69473614289368e75c03d75602b0ff0375af33e6ee65e41691c3b0ef9`, yielding branch `math-fleet/proof/c030c1e69473614289368e75c03d75602b0ff0375af33e6ee65e41691c3b0ef9`. The cached shard is w08; current ownership has not been checked by this review. Keep this leaf conditional until the prior-proof question and fresh admission are resolved. H2 and the parent remain separate obligations.
