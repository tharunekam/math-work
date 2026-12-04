# Rule 30 canonical research check — resource failure

Run: https://github.com/tharunekam/math-work/actions/runs/47287661890

Source commit: 1a455e887c09e707997990339d829f7d2989b643

The pinned compiler and canonical FormalConjectures module built successfully. Compiling WitnessTransport.lean then exited -6 after 35.692 seconds with an interpreter memory exception at the imposed 6144 MiB limit. Stdout contained no Lean proof diagnostic. This run accepted no helper theorem and did not check the full conjecture.

All 34 original artifact files are preserved in this directory; the original SHA256SUMS has 33 entries and was independently verified. job.log is the separately fetched full GitHub job log. ROOT-REVIEW.json binds the failed run, source, artifact and next diagnostic step. This archive is outside verification-inputs, so recording it does not launch another job.

Two new method-limit notes are also checkpointed alongside this receipt. Their mathematical arguments have been reviewed, but their Lean files remain unchecked until a subsequent canonical run. Neither resolves the open root obligation.
