# Verified finite remote annular second moment

Session: `sess-20261211-2248-l8f5`.

**Result:** all eleven source modules compiled with the strict pinned native
compiler and passed separate native kernel replay. All twelve owned public
exports satisfy the independent contracts in `ExpectedTypes.lean`; the
fourteen ordered recursive axiom reports use only `propext`,
`Classical.choice`, and `Quot.sound`.

The three new finite bridge modules are proved at this source commit. The
registered H2, its remaining weighted-statistic/isolation obligations, the
root conjecture and any official upstream-checker verdict remain open.

## Exact hosted provenance

- Repository: `tharunekam/math-work`.
- Source commit: `1479ff5ffb8741354e51a9968bccec5f3e0b8f78`.
- Workflow: `.github/workflows/e1191-remote-annular-l8f5.yml`.
- Run: https://github.com/tharunekam/math-work/actions/runs/48904754493
- Run attempt: 1; job: `150404660371`; conclusion: `success`.
- Artifact: `16586680828`, named
  `e1191-remote-annular-l8f5-48904754493-1`.
- ZIP size: 2,307,801 bytes.
- Independently retrieved GitHub artifact digest and downloaded ZIP SHA-256:
  `386940baa6afe3b837583fad1ca6e7835ad652077a3176ba432d764c353b1c22`.

The native runtime reports:

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

Formal-conjectures is pinned to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`. The original six endpoint
modules and unchanged C022 helper were authenticated from baseline
`b54398d401f3e68b4a8dcb278bc71edcbaba8a5c`, with the original W96 source
at `c79b371afe7bc86f13d74b1bf77136a04864a9ab` and its unchanged original
extractor. No source archive was edited.

## Native checks

Each module was compiled from its genuine relative path using:

```text
lean --root=. -j1 -M12000 -DElab.async=false -DwarningAsError=true --json -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

`commands.json` preserves each actual absolute executable path, source path,
working directory, search path, wrapper, timeout, UTC timestamp, elapsed time,
stdout/stderr digest and exit code. All twenty-six recorded commands exited
zero: the original W96 extraction, runtime download, runtime extraction,
Mathlib cache restoration, eleven strict compiles and eleven independent
kernel replays.

| Module | Compile seconds | Kernel seconds |
|---|---:|---:|
| `EndpointTriangle` | 1.520 | 6.235 |
| `DyadicMass` | 1.013 | 6.056 |
| `EndpointScale` | 1.047 | 6.094 |
| `W96WeightInput` | 7.236 | 6.828 |
| `CodeEnergy` | 1.562 | 6.093 |
| `UniformCounts` | 2.354 | 6.225 |
| `lemmas.WeightedFiberCauchyC022` | 1.251 | 6.000 |
| `lemmas.RemoteAnnularPartitionL8f5` | 2.090 | 6.648 |
| `lemmas.RemoteAnnularWindowL8f5` | 2.084 | 6.598 |
| `lemmas.RemoteAnnularSecondMomentL8f5` | 2.020 | 6.630 |
| `RemoteAnnularExpectedTypesL8f5` | 1.938 | 6.599 |

## Complete textual receipt and independent review

`raw-streams.json` contains all 78 raw stdout, stderr and resource-report
streams keyed by their original artifact paths. Every string, when encoded
as UTF-8, was checked to reproduce the corresponding artifact member
byte for byte. The complete raw compiler diagnostics and clean kernel output
are preserved; no raw text was summarized or removed.

This checkpoint includes the full summary, command records, source bindings,
runtime pins, Lake manifest, artifact manifest, independent GitHub metadata,
read-only artifact auditor, authenticated receipt and independent peer review.
The full ZIP additionally contains the staged Lean sources and native object
payloads. The checkpoint retains their exact hashes through the artifact
manifest and completed module records; it is a compact receipt, not another
complete native artifact archive.

The independent reviewer fetched fresh GitHub job and artifact metadata and
re-executed the receipt audit. Its result equals `authenticated-receipt.json`.
The audit rehashes all source and local object/sidecar bytes in the ZIP. External
cache import hashes are measurements made by the authenticated hosted driver;
those external payloads are not in the ZIP and were not rehashed locally.
The auditor does not rerun or simulate Lean.
