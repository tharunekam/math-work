# A172125 H1: verified proof and publication hold

This packet on the assigned `research/math-fleet/w04` branch preserves the complete exact proof, target, prerequisite and official checker receipts for the CLI publisher.

## Verified result

For each starting integer 1 through 100, an explicit nonempty consecutive product minus one is prime. This closes the registered finite statement `oeis-a172125.R1.H1` mathematically; it does not settle the infinite conjecture. The source converts previously known numerical witnesses to Lean certificates, with 100 cases and 236 primality lemmas.

The unchanged official checker accepted `OMA.solution : OMA.R_oeis_a172125_R1.H1`. Original and recovery checks agree on the exact proof bytes and target. A new independent artifact review verified source identities, all witness cases, the merged prerequisite and receipt hashes without repeating successful compilation.

- Exact source: `proofs/oeis-a172125.R1.H1.lean`
- Target, prerequisite, hashes and status: `submission-metadata.json`
- Original checker, helper and arithmetic evidence: `evidence/original/`
- Recovery checker and lint receipts: `evidence/recovery/`
- Independent artifact review: `evidence/independent-review.json`

## CLI publisher: HOLD

[Canonical PR #185742](https://github.com/lefttosolve2/open-math-agents/pull/185742) by green-notes is open and adds the exact proof path. Its source differs from ours. Do not publish a duplicate while it remains open. No canonical acceptance or credit is claimed for our proof.

If the competing proof is accepted, record its real outcome and author. If it closes without acceptance, recheck canonical main, closure through reductions, exact-file PRs, the site's claim and fleet ownership. Only when eligible, create a clean branch from current `lefttosolve2/open-math-agents:main`, add the one unchanged verified Lean file, push to `tharunekam/open-math-agents`, and open a non-draft `[batch]` PR. After any timeout, reconcile the exact head and existing PR before retrying. Keep research logs here.

Do not put service lease tokens or private task identifiers into commits. A publisher obtains any required live service lease through its private execution context.

Completion requires official acceptance tied to the submitted bytes and the proof actually landing on canonical main. A research archive merge is not that completion.
