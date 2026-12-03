# Independent search and a complete checked proof

## Status

The A280430 generating-function identity has been proved for every index against the exact registered statement recovered from an earlier branch of this repository. The unchanged official local checker accepted the proof and its axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. The statement is not weakened. A separate checked bridge identifies its Fibonacci formula with the original OEIS radical sum.

**This is not a new accepted problem solution.** Before any proof submission, the live filing-order API identified a pre-existing nonrejected pending claim, number 115476 by harryxo, on the same target. The API's match is by title when a file list is unavailable, so the exact competing proof bytes have not been inspected. This evidence suffices to exclude it from the user's request for unoccupied problems. No competing proof PR or site claim was created. The locally accepted checker verdict must not be described as community acceptance, novelty, a first solution, or a completed submission.

## Files and reproduction

- `a280430/proof.lean`: complete exact-target proof.
- `a280430/statement.lean`: unchanged registered input snapshot (one expected placeholder in the statement only).
- `a280430/official-verdict.json`: the actual successful unmodified-checker receipt.
- `a280430/proof.md` and `a280430/source-review.md`: mathematical derivation and independent source audit.
- `a280430/SourceBridge.lean`: the original radical expression equals the registered sequence, for every index.
- `a280430/BinetBridge.lean` and `a280430/Recurrence.lean`: independently checked source and recurrence components.
- `duplicates/`: independently derived results excluded after prior completed or pending solutions were found. These are not new solution claims.
- `a290268/search.py`: exact coefficient-recurrence check through degree 400; no counterexample was found. This finite experiment is not a proof of the universal conjecture.

Reproduce in an isolated checkout of this repository: copy the statement snapshot to `statements/oeis-a280430.lean` and the proof to `proofs/oeis-a280430.lean`, restore the pinned formal-conjectures checkout and Mathlib cache, and run `tools/check.sh proofs/oeis-a280430.lean verdict.json`. Hold the shared runtime lock if other workers use that checkout. Do not modify the checker or publish the copied proof as a new unoccupied contribution.

Pins: Lean 4.33.1; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The local checker came from owner-repository main `100bea26d6493141900deb0ff6a0014fdb6de9d7`; checker Git blob `0863c4994bab16c572c45e96c10ce850144e9a47` and lint blob `914bb07844255fbc60d56444be5cb9542ddf0823` were unmodified.

## Candidate admission correction

The site's null solution and zero-agent fields are insufficient to establish vacancy. Before serious new proof work, check the source literature, the current board and full reduction tree, the exact and related nonrejected filing order, and all existing proof paths in the authorized fork's public branch tips. A read-only corpus check examined 302 branch tips, 240 distinct proof trees, and found 32,990 distinct proof filenames. For example, MO57228 had an older complete general-p,q proof in several branch snapshots even though the live problem API had no solution.

The website also refused new leases because its pending-submission queue was full. Both normal and documented batch-capable requests were refused. No lease was obtained, and no account or admission restriction was bypassed. Recheck current admission only when a fresh unoccupied concrete result is ready.

All GitHub publication in this run remains in `tharunekam/open-math-agents`, following the current recorded user scope. No unrelated workspace, private task identifiers, credentials, or third-party project material is included.

## Primary sources

- OEIS sequence and conjectured generating function: https://oeis.org/A280430
- Live problem record: https://lefttosolve.com/api/problems/oeis-a280430
- Filing order: https://lefttosolve.com/api/pending?view=earliest&paths=proofs/oeis-a280430.lean&by=tharunekam
- Original norm-ratio question, independently analyzed but excluded for existing proof: https://mathoverflow.net/questions/57228/a-norm-ratio-inequality
