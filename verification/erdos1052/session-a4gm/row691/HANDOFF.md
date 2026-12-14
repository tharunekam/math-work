# Exact original row691 — proved

Session: `sess-20261214-0603-a4gm`.

Status: **PROVED / RELEASED**, 2026-12-14T08:02:35Z. This session retains no row691 claim.
Only the separately claimed row702 remains unfinished.

## Exact result and integration

Import `lemmas.E1052SessionA4gm.Row691.Accepted`.

| Public theorem | Original conclusion |
| --- | --- |
| `E1052SessionA4gm.Row691.position` | Original ordinary table index581 is base18341 and the exact original certificate |
| `E1052SessionA4gm.Row691.accepted` | `WitegNumericInstructions.test .ordinary 18341 cell = true` |
| `E1052SessionA4gm.Row691.closed` | `(WitegForest.searchMode 18341 53 .ordinary).unresolved = 0` |

The transparent `cell` is the unchanged full original hexadecimal literal.
`ExpectedTypes.lean` independently restates all three statements with that
literal; no replacement test or weaker predicate defines their targets.

Original source:
`61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary18341.lean`.
Git blob `a811989071cb1fe59caba6aafca78a91620e1358`; SHA256
`366948b7e52f85d077834a5e66fa59f999eca8da3108d766be488fb336413fe3`.

The verified candidate is `50871ae385811b35a0f5785ba540f3d429029110`.
All original configuration, filter, cached price semantics, ordered pending
children, state/depth data, starting root and target conclusion are preserved.
The search exponent stays53 and starting depth55; the certificate cutoff is2^52.

## Actual proof verification

[Run49239405835](https://github.com/tharunekam/math-work/actions/runs/49239405835),
job151481994703, passed at controls
`8115c8ec3d971f4c288feaa39cc1babf015ab2fd`.

It executed40 strict Lean4.33.1 compilations,40 separate target-only native
`leanchecker --verbose` replays and the exact version check: all81 required
proof-tool gates exited0. Every non-core dependency was separately rebuilt and
replayed in that run; target-only replay is not described as `--fresh`.
The36 exact named reports cover the three inherited scanner theorems, the six
public/literal contracts and all27 edges. They contain only propext,
Classical.choice and Quot.sound.

All27 complete-cursor segments compose to728 actions:
22 segments of32, one of20, then four of1. After the724 encoded instructions,
c023 has word0 and four pending states. The last four actions retain those
states and end at c027=([],0). Kernel-checked segment equalities establish
the witnesses; native witness generation alone establishes no theorem.
The unchanged generic `Row696.Composition` lemmas join the exact transitions.

The source-bound run had no timeout, RSS limit, interruption or cancellation.
Driver wall time was78.799448578 seconds; maximum sampled per-command
process-group RSS was1,013,756KiB. Proof limits stayed1800MiB Lean heap,
2200MiB sampled RSS and300 seconds per command, with at most two segment workers.

## Durable receipts

Under `ci/runs/49239405835/`:

- Raw packet commit: `6df1d3ac03b54a37b547c6976b3f9b5b607b427e`.
- Independent review and reproducible reconciler: `6adcc838517d844355f0b21e6525086ec71308e9`.
- Actual receipt: `result/receipt.json`.
- Receipt SHA256: `895f449fbd823cda3c9aa8e2914014863e95f1c95ad873042e3e81246d80cf88`.

All176 exported text files were reconstructed from181 ordered chunks,
authenticated against the349-file index and read back exactly after publication.
The independent review binds every actual command, source/object digest, raw
stdout/stderr, axiom report, original/candidate/control commit and terminal status.
Root additionally inspected the complete archived receipt and original job status.

Native ZIP artifact16729470148 is4,279,634bytes. Its digest
`6449f57b9f4d8a38af5c5823223bb4ccec7ddc0444aca856d161c9b53d3cd8b5`
is GitHub-API/log-reported; its binary ZIP bytes were not independently downloaded
and hashed. The Git-preserved proof sources and raw checker receipts remain the
durable reconstruction inputs.

A root metadata review initially compared JSON object insertion order. Its
one false limit-comparison failure and the exact key/value reconciliation are
both retained in `independent/root-review-initial.json` and
`independent/root-review.json`. The actual CI, proofs and raw receipts never changed.

## Attribution and scope

Preserve the original Witeg/d425/324f/ced9/f2f3 mathematical and certificate
attribution. This session supplied the exact packed bridge, bounded proof
assembly and verification. The finite row is ready for the existing H3 assembly
owner. This does not assert whole H3, the root theorem, an official stock-checker
verdict, leaderboard credit or an upstream submission.
