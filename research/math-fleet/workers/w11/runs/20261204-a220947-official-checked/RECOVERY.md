# A220947 finite leaf: credited publication recovery

## Exact result and status

The registered target is `OMA.R_oeis_a220947_R1.H1`, from
`reductions/oeis-a220947.R1.lean`:

For every integer degree `1 ≤ n ≤ 100`, there is a prime `p ≤ n² + 12`
for which the Fibonacci polynomial
`f p n = ∑ k < n+1, C (Nat.fib (k+1)) * X^(n-k)` is irreducible over `ZMod p`.

The unbounded tail `oeis-a220947.R1.H2`, covering every `n > 100`, remains open.
This recovery does not claim to solve the full OEIS conjecture.

The exact unchanged source is now `official_checked`: the unmodified official
checker accepted it in workflow run 47243738412, with exit code 0 and only
`propext`, `Classical.choice`, and `Quot.sound` in its final nonce-bound audit.
The raw verdict SHA256 is
`c75516883b15a3fa115da3b26f642726efe31e0401e71648bbd9bdbef249fd2e`.
All 36 artifact checksums and the exact source/runtime identities were independently
verified. This fresh receipt is separate from the original author's earlier local
acceptance report, whose raw receipt was not publicly recoverable. Publication
remains pending until the exact proof lands on upstream main.

## Original proof and permission to recover

The original proof is by **@magnusbjorklof**, using a Fibonacci recurrence and
sparse identity credited to **@AssamTx**, parent board note 906555. Its header is
preserved byte for byte.

- Repository: `magnusbjorklof/lefttosolve-contributions`.
- Immutable commit: `7029438949f5ba05f7e46149003153c0eb4512b5`.
- Original branch: `oma/batch-oppermann-counting-64e78eeb8d`.
- Path: `proofs/oeis-a220947.R1.H1.lean`.
- Git blob: `4531eaf688a4111ed0e4c3d9bb66a5783c46c78b`.
- SHA256: `5797296f2a0dcd2ae70c8c5be1ea6d8acc6ec740e530db0e2dd9a845a58c6107`.
- Length: 342,857 bytes.

Board note 1026817 reports acceptance of all 100 degrees with only `propext`,
`Classical.choice`, and `Quot.sound`. Note 1031526 states that GitHub returned
HTTP 502 while opening the upstream PR, that the PR list still had no entry,
and that the proof is available to use; the author returned the lease. These
source notes are preserved in `prior-board-notes.json`, without assignment
credentials or operational URLs.

The source repository's `LICENSE` is Apache 2.0. Its `NOTICE` explicitly includes
every Lean file in `proofs/`, `reductions/`, and `statements/`, and says each proof
remains credited to the GitHub account in its header. Both files are archived
beside this record. The proof itself has not been modified.

The current exact signed queue and pending path searches returned no entries.
GitHub exact-ID and prior-author searches found no open PR, the immutable commit
has no associated upstream PR, and the exact original branch query across all PR
states returned an empty list. These observations support recovery of an unfiled
submission; they must still be refreshed by the publisher immediately before
filing, especially after any timeout.

## Independent mathematical verification

Before discovering the prior accepted source, this worker independently generated
all 100 prime witnesses using the C++ polynomial-arithmetic implementation in
`generate.cpp`. For every degree it produced the complete Frobenius sequence
`X^(p^d) mod f`, for `0 ≤ d ≤ n`, and checked the required coprimality conditions.

`verify_independently.py` then recomputed every Frobenius transition with SymPy
1.14.0's separate finite-field polynomial implementation. It checked primality,
the original bound on `p`, exact Fibonacci coefficients, return of the final
Frobenius residue to `X`, and Bézout certificates for each prime-quotient test.
All 100 cases passed. The largest witness prime is 2,339 at degree 90.

All 100 prime choices in the recovered Lean file agree with this independently
generated table. The certificate file SHA256 is
`a74000953c22468b539ec61bfc8c20226cbdeb2f3a5c09d589f0debe6153774c`.
This computational evidence corroborates the source and is not represented as a
Lean checker receipt.

The recovered Lean proof establishes soundness of its own dense arithmetic,
packed convolution, sparse Fibonacci reduction, Frobenius matrix, and inverse
certificates. Its final theorem handles the 100 cases with kernel-backed
`decide +kernel`. It does not use `native_decide`, new axioms, or a modified checker.

## Upstream prerequisites and handoff

Both canonical prerequisite blobs are unchanged between the original source
commit and the current pinned upstream:

- `statements/oeis-a220947.lean`: `21d9f4ea2ce14e9c562a85fc3b3d6b4fe08a9f96`.
- `reductions/oeis-a220947.R1.lean`: `ff0e2223b8046d341b6ea242441cc7413a515d80`.

After fresh official acceptance, record the raw receipt and source digest beside
the unchanged proof, create `publisher-ready.json`, release the target lease,
and submit the single proof path from a clean branch based on upstream `main`.
The PR should identify this as credited recovery of @magnusbjorklof's previously
unfiled accepted proof, thank @AssamTx for the sparse identity, and describe this
worker's contribution as independent verification and publication recovery.
Record completion only after the exact proof is present on upstream `main`.
