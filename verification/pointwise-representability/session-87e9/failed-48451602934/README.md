# Failed original 85-theorem closure run

[Run 48451602934](https://github.com/tharunekam/math-work/actions/runs/48451602934), job 148828956874, used exact source/harness commit `34c855a4d02ee39e723cc761884d248b72f1ad5c` and ended in failure. The first two inherited modules compiled, passed their named axiom audits, and passed fresh kernel replay. Their 18 public theorems were audited. Compilation stopped at the third module, `lemmas.SunPeelingIteration87e9`, so the 85-theorem closure was not accepted and the certificate and schedule modules were not reached.

[artifact.zip](artifact.zip) is the complete original 329,596-byte artifact, containing all 55 original files, including compiled binaries. SHA-256: `cd8460e31705168e7684b189a94bd85df8e6097cc62cc7aabe79d7e6d3d4e0d2`. All 45 original text files are mirrored byte for byte. [archive-index.json](archive-index.json) records every original file's byte count, SHA-256 and Git blob SHA. The complete original [Actions job log](actions-job-148828956874.log) is also preserved.

## Exact diagnostics

[compile-3.stdout](compile-3.stdout) contains the compiler's original JSON messages; [compile-3.stderr](compile-3.stderr) is empty. The [raw receipt](receipt.json) binds these logs, command flags, source identities, earlier successful module/audit results and final failure.

- Line 121: a definition depends on noncomputable `List.flatMap`.
- Lines 139, 142, 146 and 149: exported reflexivity proofs need their unfolded definitions exposed.
- Line 248: `chargedRows` realization failed and `simp` made no progress.

The exact submitted Iteration source is [project/lemmas/SunPeelingIteration87e9.lean](project/lemmas/SunPeelingIteration87e9.lean). This archive preserves the failed inputs and diagnostics before any repair. It makes no acceptance claim about later repaired sources.

The registered problem is not solved, this was not an official stock-checker run, and no upstream acceptance is claimed.

Session: `sess-20261210-010820-87e9`.
