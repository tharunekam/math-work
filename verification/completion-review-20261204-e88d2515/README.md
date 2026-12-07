# Completion support for existing W04 and W08 work

This packet contains independent review of two existing Lean proofs. It preserves the current owners' publication lanes. It creates no new proof claim, proof submission, worker lease, or publisher-ready marker.

| Obligation | Mathematical and verification result | Publication observation |
| --- | --- | --- |
| OEIS A354457 | Full registered equality of minima for every n ≥ 2. Archived exact source, authentic accepted Lean verdict, fresh lint, and independent mathematical review agree. | Signed receipt 11279 contains the exact proof SHA-256 and remained queued at this review. The existing publisher owns it. |
| Erdős1052 exact H3 ending `.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3` | parker-spec's unchanged 8,318-byte proof has an accepted stock-checker verdict at C2. All six prerequisite reductions and checking tools are unchanged. No canonical proof or compositional ancestor closes this obligation. | The central archive already queues these bytes; manual publication must reconcile that queue and preserve original credit. No new upstream PR was opened here. |

## Files and evidence

- `a354457-review.md` checks the full mathematical argument, statement fidelity, source identity, historical GitHub Actions artifact, pinned environment, and both saved finite checks.
- `a354457-lint-current.json` is the fresh unmodified linter output against upstream `0cc0dcf5613625a17aae6bd296814ff4fb73b31e`.
- `a354457-queue-observation.json` records the existing receipt from [the live submission endpoint](https://lefttosolve.com/api/submissions/5d8552b46dfc9f5a11686e8b). It is a status observation; intake and queue state do not establish an upstream merge.
- `w04-h3-independent-review.md` identifies the original author, checker run, exact checked commit, prerequisite comparison, and publication reconciliation.
- `w04-h3-input-comparison.json` binds all 109 recorded input paths to their Git modes, blobs, and SHA-256 values. Of these, 105 current canonical inputs match; three publication helpers changed and the candidate itself is absent.
- `w04-canonical-closure-result.json` records the source-level upper-bound computation for all 5,366 canonical reductions and 3,946 proof paths. All seven scoped nodes are absent.
- `w04-canonical-closure.py` replays the closure audit using native Git without network reads. It requires the specified commit and blobs to be present locally.
- `w04-h3-second-review.json` records a separately implemented recursive closure audit and independent verification of the 109 input rows. It also clarifies that the original `canonical_file_count` field counts the 105 exact matches; 108 of the paths exist in total.
- `manifest.json` binds the packet files by SHA-256.

The input and closure observations were also checked against upstream `7c94be205c8b1b06b37bdc8ebb3db46a63524496`. That later tree made no change to the relevant tools, data, or Erdős1052 proof/reduction family.

## Owner integration

At control commit `e022387fe3d04747a4e31abb73be37e21703fcb2`, W04 generation 12 and W08 generation 13 belonged to other active sessions. The live control branch remains authoritative. This review belongs on an isolated verification branch and does not alter either worker's state or branch.

The active owners can copy these review files into their append-only run directories on `research/math-fleet/w04` and `research/math-fleet/w08`, preserving hashes. H3 findings were delivered in [issue 43](https://github.com/tharunekam/math-work/issues/43#issuecomment-7396506875). A354457 publication coordination is in [issue 1](https://github.com/tharunekam/math-work/issues/1).

For A354457, follow receipt 11279 and repair that existing submission only if an actual rejection identifies a defect. For H3, recheck canonical closure, all-author filing precedence, signed receipts and the deterministic fork branch under the current target lease before publishing. Preserve parker-spec's original source and credited PR body. A verified H3 intermediate result does not resolve the whole Erdős1052 problem.

## Reproduce the closure audit

From a repository containing the recorded canonical objects:

```sh
python3 w04-canonical-closure.py /path/to/open-math-agents 0cc0dcf5613625a17aae6bd296814ff4fb73b31e closure-replay.json
```

The algorithm grants every canonical proof path success and grants any unparsed reduction success without prerequisites. This over-approximates possible closure. All 5,366 reduction interfaces were parsed in the recorded run, and none of the seven target/ancestor nodes entered the computed set.

This session inspected archived kernel verdicts and replayed independent audits. It did not manufacture a new kernel-check receipt or claim a new mathematical discovery. Historical priority and independent community acceptance of A354457 remain separate from formal correctness.

