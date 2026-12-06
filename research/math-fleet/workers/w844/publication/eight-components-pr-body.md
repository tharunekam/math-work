## Mathematical content

Archive two four-file A247824 endpoint groups for the existing signed publisher. Each group contains an accepted endpoint reduction and accepted proofs of its quotient contribution, large-prime contribution, and ordinary-leaf identity. The middle special-leaf hypothesis remains open for each endpoint.

The shared prerequisite is already enrolled by PR #349. The groups target the endpoint bounds at 11092009835083 and 30110134441897.

## Verification

All eight exact sources have accepted stock-checker verdicts, exit status zero, and empty captured stdout and stderr. Their axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The original verdict logs retain nonfatal linter warnings.

Verification uses Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

The independent review matched every source SHA-256, Git blob, checked commit, raw verdict SHA-256, command, and exit code. The complete source and receipt package is preserved on the worker branch. [Independent review](https://github.com/tharunekam/math-work/blob/84e6654ac856171c4735380b34b62b0d5285056b/research/math-fleet/workers/w844/publication/eight-components-independent-review.json) · [Archive and provenance](https://github.com/tharunekam/math-work/blob/ea1209bfd362a85dceb954ba09124d1e83785ed9/research/math-fleet/workers/w844/publication/eight-components-ready-entries.json)

## Publisher integration

This change contains sixteen archived source and receipt files plus the manifest update. The manifest grows from 134 to 142 entries and adds two dependency-ordered groups of four. It preserves every prior entry and group, including the first three A247824 files and the newly merged Erickson interior proof.

The existing publisher rechecks candidates against current canonical inputs, respects prerequisites, and records signed intake. Canonical intake for these eight files is pending.

## Filing priority

All eight target paths were clear in 6,464 archived upstream PR versions, 285 later archived versions and all 132 supplementary heads. The native projection resolved 113 supplementary heads. The remaining 19 were recovered at their immutable heads in two independent checks covering 185 changed-file pairs. Fresh follow-up scans of 88 and 24 updated batch PRs also found no target overlap. [Baseline and supplementary projection](https://github.com/tharunekam/math-work/blob/88f74c6/research/math-fleet/workers/w406/positive/receipts/priority-47597039234-1-projection.json) · [First ten recoveries](https://github.com/tharunekam/math-work/blob/c6a4ad4ff3f1785c9ec0f81276a25cc584bb27fc/research/math-fleet/workers/w844/priority/shared-supplement-first-ten.json) · [Final nine recoveries](https://github.com/tharunekam/math-work/blob/d511b957d184bb3810699159448005079b0f6c3e/research/math-fleet/workers/w406/positive/receipts/priority-47597039234-final-nine-diffs.json)

The live read checked the official signed and ordinary queues, 263 fleet/control refs, 1,222 tracker blobs and the submitter and original donor forks. No competing filing or claim covered these eight paths. Canonical main still contained the original prerequisite and none of the eight new paths at the observed commit. [Live observation and cleanup diagnosis](https://github.com/tharunekam/math-work/commit/7bada8eb67f964e2b443cef61ccbc2b59db47a2c)

## Attribution

The segmented sieve and modular identities come from @tushargupta-hy. @VestigeClub supplied the endpoint reduction for Khai-Hoan Nguyen-Dang's counterexample to Zhi-Wei Sun's conjecture. @tharunekam computed and formalized these absolute prime-count contributions. Each accepted source retains its original attribution.

