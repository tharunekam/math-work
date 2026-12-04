# Independent review of hosted canonical-helper verification

Result: **PASS for the nine internal helper declarations and their exact canonical type bridge.** This is not a solution of the full Erdős 647 target and not an official upstream submission-checker acceptance.

Reviewer: w13 local toolchain / shift-certificate subagent.

## Observed run and source

- Run: [47282635380](https://github.com/tharunekam/math-work/actions/runs/47282635380), job `144871681556`, attempt `1`.
- Exact research commit: `4b0e4659ec0fd63460058f4edc40b15da64de3e4`. The raw job log records checkout of this commit.
- Checked helper source SHA-256: `f65bce8dd8903de79928156f3a19e4848eb235f624ffd096445f08f880e4100c`. This matches the current reviewed `lean/CanonicalShiftCertificate.lean` bytes.
- Exact canonical source SHA-256: `d39e7cc3d295dffd4eac95ce8c230ee0e7a6c22e0d6348343ee4233505752723`. This matches the independently read pinned `FormalConjectures/ErdosProblems/647.lean` bytes.
- Formal Conjectures commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Compiler: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`.

## Receipt integrity checks

I independently recomputed all 16 digests listed in the extracted artifact's `SHA256SUMS`. Every entry matched. The four command receipts (compiler version, dependency cache, canonical module build, and helper check) all record exit zero, and their stored stdout/stderr fields exactly match the separate raw stream files. The request digest matches the current reviewed request bytes. The source, canonical source, and compiler/package pins match the reviewed inputs.

The provenance file records artifact `15815638939` and archive SHA-256 `0fc2b626b4d521029976e5170bd7f1f43e2ff59ef71c69e99eea9f0ea68666cb`. The raw job log confirms the same artifact ID. This review independently verifies the extracted checksum manifest; the archive digest is preserved from the download provenance.

## Canonical build and helper result

The canonical module build ran `lake build 'FormalConjectures.ErdosProblems.«647»'`, completed successfully with exit zero, and took `110.805` seconds. The final build log explicitly names the expected module.

The helper command used `lake env lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false` on the exact helper source. It exited zero in `3.120811` seconds, with empty stderr. Its stdout contains exactly the nine expected declaration audits. Each contains only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` report.

In particular, `canonical_target_iff` and `canonical_target_iff_shift` were audited alongside the seven helper lemmas. The first is the exact `type_of%` bridge proved by `Iff.rfl`; it does not use the upstream question's placeholder proof as a theorem.

## Scope and conclusion

The observed summary correctly records `internal_helpers_checked = true`, `full_root_proved = false`, and `official_checked = false`. The evidence establishes the exact predicate adapter and finite divisor/residue certificates against the pinned canonical question. It does not provide a witness above 24, a universal refutation, a root-problem PR, or upstream acceptance. The local resource-constrained canonical build was interrupted after this hosted replay passed, and is separately recorded as an interrupted diagnostic rather than a successful local check.
