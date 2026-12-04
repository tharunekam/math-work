# Recovered catalog-completeness certificate

**The exact existing corner-catalog CNF was rebuilt and independently refuted locally. Both the pinned unmodified drat-trim checker and the original published positive-RUP checker accepted the new certificate.** The complete reconstruction, solver and two checks took **2.923 seconds** under the initial 120-second budget. No network access or full-board search was performed.

The input is the already-claimed lemma from lania980's release `495a5e2f373c278093b098f5fce14fea72b1bca0`: a 17×17 corner, with full tile footprints and at most three holes, cannot avoid all four listed two-hole patterns and all 658 listed three-hole patterns. It is a reusable dependency for the C3333 encoding. This external certificate does not yet establish its Lean encoding bridge or solve the full A214294 target.

## Exact input and actual new proof

The saved archive manifest contains search logs and other evidence, but no catalog-proof bytes. The source-only release likewise records the original certificate hashes rather than the proof. This recovery therefore used the installed PySAT 1.9.dev24 / CaDiCaL 3.0.0 backend to produce a **new certificate for the byte-identical old input**. Its proof hash is intentionally recorded separately from the old CaDiCaL 2.1.2 certificate.

| Artifact | Bytes | SHA256 |
| --- | ---: | --- |
| `catalog-proof.cnf` | 722,828 | `7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839` |
| `catalog-proof.drat` | 3,270,129 | `f268b4e91a68052f746537129a1e82be24b05414b24e17079d773d816c79ed8c` |
| `catalog-proof.lrat` | 9,135,355 | `cf02ae24978ef32d7808d20ee6757ee9ac489f734fa608b233b90973a06a2cce` |
| `input-core.cnf` | 308,129 | `ff02d0a727a7926baed392922323e0bf89a1b56dc51f37b88eed493f57f1f600` |

The input has **2,308 variables, 56,519 clauses, 1,152 legal full-footprint placements and 289 required cells**. The reconstruction reran the source's independent geometry/clause audit and checked all **662 physical positive controls**. The ordered pattern table was recovered directly from the pinned witness records and compared with the saved table. No additional solver assumptions or clauses were supplied.

The new raw proof used 30,180 conflicts, 66,195 decisions and 4,085,754 propagations. Solver time was **0.875 seconds**. Its checked core contains **23,166 original clauses**, **19,836 derived RUP clauses**, **zero RAT clauses**, and **1,183,030 resolution steps**. The old retained proof had 21,705 derived steps; equality with that old trace is not needed because this actual new trace was independently checked against the exact old CNF.

## Verification

1. Unmodified drat-trim revision `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` checked the raw binary DRAT and emitted the text LRAT/core. It reported `s VERIFIED` in 0.811 seconds.
2. The original published `check_lrat.mjs` checked that emitted text LRAT independently, accepting exactly 19,836 positive-RUP additions and a derived empty clause. The command completed in approximately 0.704 seconds including Node startup.

The checker C source and JS checker are included. The C-source SHA256 is `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`; the executable used was `b6974d090765ed6191d94fede7a082e58b5020c655865a27a2ad98214f6a3f74`. The original JS checker hash is `fb33a5c3d8b98f5feca0f57d531d069aad219d7f045bb187bd7ca71324541508`. Its exact published bytes were recovered by restoring the final CRLF in a **new local copy**; the frozen math-work source was not edited.

`recovery-result.json` is the final verification receipt. `solver-result.json` deliberately retains `proof_checked=false` because it records only the solver's stage; the final receipt records both successful independent checks. The command logs preserve the actual checker verdicts.

## Recheck without running a solver

The retained LRAT alone can be checked using Node and the supplied original checker:

```sh
node source/check_lrat.mjs catalog-proof.cnf catalog-proof.lrat
```

The raw binary proof can also be checked by compiling the included unmodified drat-trim source:

```sh
gcc checker/drat-trim.c -D_DEFAULT_SOURCE -std=c99 -O2 -o checker/drat-trim
checker/drat-trim catalog-proof.cnf catalog-proof.drat -i -t 25
```

Use `catalog-proof.cnf`, whose original clause numbering the LRAT references. `input-core.cnf` is a dependency summary and must not be substituted as though it retained the same clause IDs.

## Bounds and preservation

The first attempt had an absolute **120-second** outer limit, a **60-second** solver budget, **64 MiB per-output-file limits**, and a **512 MiB disk reserve**. The raw DRAT, emitted LRAT and all other outputs stayed far below those limits. The completed run has no live child process.

All new files are confined to `c3333-catalog-review`. Frozen source hashes were compared before and after. The bridge bundle and prior-case bundle manifests remain unchanged. No claim, lease, worker-state update, publication or remote operation was performed. `official_checked`, `kernel_checked` and `full_root_solved` remain false.

`certificate-bundle.tar.gz` is a deterministic compressed archive of this complete replay payload, with `PAYLOAD-MANIFEST.json` containing decoded file hashes. `MANIFEST.json` additionally records the compressed archive's own hash. The original proof bytes remain available beside the archive for immediate local verification.
