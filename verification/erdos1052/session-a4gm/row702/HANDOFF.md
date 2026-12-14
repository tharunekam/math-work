# Exact original row702 — proved

Session: `sess-20261214-0603-a4gm`.

Status: **PROVED / RELEASED**, 2026-12-14T08:22:44Z. This session retains no row702 claim.
The separately claimed rows709 and714 remain active.

## Exact result

Import `lemmas.E1052SessionA4gm.Row702.Accepted`.

| Theorem | Unchanged original conclusion |
| --- | --- |
| `E1052SessionA4gm.Row702.position` | Original ordinary table index403 is base13697 and the full original cell |
| `E1052SessionA4gm.Row702.accepted` | `WitegNumericInstructions.test .ordinary 13697 cell = true` |
| `E1052SessionA4gm.Row702.closed` | `(WitegForest.searchMode 13697 53 .ordinary).unresolved = 0` |

The transparent cell definition is the exact original hexadecimal certificate.
ExpectedTypes.lean restates the table, Boolean and semantic conclusions literally.
Original configuration exponent53, initial depth55, filter, cutoff2^49,
price semantics, all cursor fields and final conclusion are unchanged.

Original source is
`61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary13697.lean`,
blob `126a3b52aa4d1c5f216bddf277444d1e85e95821`, SHA256
`9799b7810bfc4d838020a395a395e7f6b2ab8b495e1eee27385490168568294b`.
Verified candidate: `088aa2517af16fdc50c81ab93d74687ab75a564c`.

## Actual kernel verification

[Run49242222715](https://github.com/tharunekam/math-work/actions/runs/49242222715),
job151491267184, passed at control commit
`6c3d8de826fc26558d6c94dd798f08ed4c309f19`.

All40 modules compiled strictly with the exact Lean4.33.1 release. Every module
then passed a separate actual `leanchecker --verbose` replay. Together with the
exact version check, all81 proof-tool gates exited0. Target-only replay is not
described as `--fresh`; every non-core dependency was independently rebuilt
and replayed in the same run. All36 exact named axiom reports contain only
propext, Classical.choice and Quot.sound.

All27 complete-cursor edges were proved, composing788 actions:
24×32+18+1+1. After786 encoded instructions, c025 still contains two pending
states at word0. Both final steps are retained and c027 is exactly([],0).
Native generation supplied literals only; the actual kernel checks establish
the transitions. Generic Row696.Composition is unchanged and all assembly
helper names remain explicitly qualified.

Driver wall time:106.488061571 seconds. Maximum sampled per-command process-group
RSS:988456KiB. No required gate timed out, exceeded a watchdog, was interrupted or
was cancelled. Limits remained1800MiB Lean heap,2200MiB sampled RSS,300 seconds
per proof command, with at most two segment workers.

## Durable evidence

Complete evidence is under `ci/runs/49242222715/`.

- Raw packet: `4f8f3ae989e2aa3e0b756cd381925142e4a4f9b7`.
- Independent review and reproducible reconciler: `ae79cac1eb689884b2b286bb9bb3326abb5f77aa`.
- Actual receipt: `result/receipt.json`.
- Receipt SHA256: `ceba6b1a5676eb7cbefa267f6c092175baa2faec7d7658a2bb9b4ac1fcaf4c4a`.

All176 exported text files were reconstructed from181 ordered chunks and checked
against the349-file index. Published raw files and independent evidence passed
exact immutable readbacks. Both reviewers reconciled all actual commands,
source/object hashes, full stdout/stderr, named axiom reports and terminal
metadata. Root separately read the original successful job status and complete
archived receipt; its full inspection is retained in `independent/root-review.json`.

Native artifact16730530727 is4186323bytes. Digest
`aa7db1599e0b8f4795c32bb404e90d41a21de063471835ae643882dcdd463621`
is GitHub-API/log-reported; its binary ZIP bytes were not independently downloaded
and hashed. The exact source and raw checker receipts are preserved in Git.

## Scope and attribution

This row is available for the existing H3 assembly owner. Preserve the original
Witeg/d425/324f/ced9/f2f3 certificate and mathematical attribution. This session
provided the exact packed bridge, bounded assembly and verification.
No complete H3, root theorem, official stock-checker verdict, leaderboard credit
or upstream submission is asserted.
