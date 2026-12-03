# Final PR verdict artifact audit

This local helper audits only `oeis-a352632.R1.H1` and `oeis-a343411.R1.H1`. It follows the already observed accepted PR119 evidence shape: an actual successful `check-proof` job, the exact proof source S, the tested synthetic merge M, and the two-file `verdict` artifact. It neither runs Lean nor accesses GitHub, extracts files, changes CONTROL, merges a PR, or writes an audit record. A successful result is printed to stdout only.

## Usage

Fill `EXPECTED.template.json` from controller-authenticated **actual** PR, run, full raw job, commit, and artifact responses and the authenticated decoded job-log retrieval record, plus the already verified exact proof identity. Null fields represent unobserved required evidence and must remain null until observed. The helper rejects missing evidence, pending work and skipped gate steps. Run only after the actual archive exists:

```bash
python3 finite_pr_acceptance_audit/verify_pr_artifact.py \
  --expected /absolute/path/actual-expected.json \
  --zip /absolute/path/verdict-artifact.zip \
  --proof /absolute/path/frozen-proof.lean \
  --job-log /absolute/path/authenticated-job.log
```

Metadata authenticity is supplied by the controller's authenticated reads. The helper checks their consistency and exact byte bindings; it cannot authenticate caller-created JSON by itself. Full API responses can replace the compact template objects.

## Required bindings

- The same-owner PR targets `main` and has head S. Its exact proof bytes match the supplied SHA-256 and Git blob.
- The completed successful run is named exactly `check-proof #<PR number>` and is the `pull_request` workflow `.github/workflows/check-proof.yml`, with head S. Its actual PR association names this PR and source S.
- The completed successful job has the exact run ID and attempt. **Only attempt 1 is supported; any rerun is rejected.** This bounded policy binds the run-level artifact to its sole attempt without inventing an artifact run-attempt API field. Exactly one actual `Compile and audit axioms` step and one `Fail unless accepted` step must each be completed with conclusion `success`; skipped steps fail.
- M is an authenticated same-repository commit with exactly two parents: the first equals the base SHA in this actual run's PR association, and the second equals S. The authenticated decoded job-log retrieval record must bind to the same repository, job, run and first attempt; its exact byte count and SHA-256 must match the log bytes parsed. The helper recognizes the actual PR124 checkout format: timestamped exact merge fetch for this PR, its checkout, then `git log -1 --format=%H` immediately followed by the full M. These unique records must occur in that order. Job `head_sha` must be either this verified S or this log-bound verified M. No assumption is made about which of the two a GitHub job response uses, and no other SHA is permitted. The run-associated base is used because current main may have advanced after the run. Supply the actual tested M; do not substitute the later final merge commit.
- The artifact is named `verdict`, is not expired, and binds to the exact run and S. Its compressed size and SHA-256 digest must match authenticated metadata. The ZIP is parsed from those same in-memory bytes and must have valid CRCs and exactly two safe regular-file payloads: `pr.txt` and `verdict.json`.
- `pr.txt` must contain the actual PR number and newline. The accepted verdict must name the exact target, canonical proof path, H1 declaration, reduction, import and `OMA.solution`. Its log must be one complete actual axiom report containing only `propext`, `Classical.choice` and/or `Quot.sound`, with no `sorryAx` or bypass flag.

This is a narrow acceptance-artifact check. Full source, guard, runtime and dependency verification remains in the separately reviewed prepublication evidence. The printed result does not establish the final repository merge, coordinator acceptance, H2, or the unbounded parent conjecture.

The checkout format was read from the authenticated actual PR124 job141797919942 log (SHA-256 `0f05de71683d6cfc3958cfd409909361e7be674271281a78ab4ae9675da12bdc`). The helper has not been executed; preparation performed only static Python/JSON syntax checks and inspection of those real bytes. No synthetic artifact or runtime result was generated.
