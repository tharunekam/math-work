# Historical Grötzsch 727-leaf proof acceptance

Session: `sess-20261214-0559-941d`. Scope: authenticate the original W9061605 real-weight donor evidence; preserve original author and graph/certificate attribution. This archival commit does not claim new Lean execution, new independent kernel replay, adapter closure, or registered Erdős 128 acceptance.

## Authenticated result

Original workflow [47996453890](https://github.com/tharunekam/math-work/actions/runs/47996453890), attempt 1, succeeded at source commit `f3cf526450479c738223ebe74b4e9262641d5741`. All 15 jobs succeeded, including all 12 real shards and the real final assembly. The exact original source bundle, all 12 real receipt bundles and the final theorem bundle were downloaded and their byte lengths and GitHub SHA256 digests independently verified in memory. Every source hash, compiler identity, source commit, run ID, plan hash, exit code and raw log hash was checked.

The source archive contains 2,909 Lean files (85,814,744 bytes), including 1,455 real modules (80,893,241 bytes): 727 leaf proofs, 726 split proofs, one base and one endpoint. The actual real import graph has exactly 727 leaves and 726 splits. All real source entries match the original plan. No `sorry`, `admit` or `axiom` token was found in these sources. The historical compiler command is `lean --trust=0 -j1 -s 131072 -o MODULE.olean MODULE.lean`, with Lean 4.33.1 compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. This is genuine historical Lean acceptance, not fresh execution in this session.

The final printed theorem is `GPathReal.heavy_path_sparse_half` over arbitrary `Fin 11 → ℝ` weights, with nonnegativity, mass one, the sixteen original independent-set bounds at 2/5, and heavy path {0,1,7,9} at 1/2. Its conclusion preserves dominated nonnegative half mass, `Extreme`, and ordered energy at most 1/25. The original fresh-import axiom report lists exactly `Classical.choice`, `Quot.sound`, and `propext`.

## Boundaries of this receipt

The original compilation did not use warnings-as-errors. Its real shard logs contain 2,594 warnings across 555 modules; the final endpoint contains 18 redundant `change` warnings. The 89 final join module logs are empty. The original pipeline performed no independent leanchecker replay. Accordingly, this packet does not establish strict-warning acceptance or independent kernel replay.

The 12 original real object ZIPs total 4,106,746,564 bytes. Their GitHub IDs, sizes and digests are recorded but their bytes have **not** been downloaded or authenticated by this archival audit. Before reuse, independently verify each ZIP's size/digest and its exact object-family manifest, source hashes, original run/commit/plan/compiler binding, shard module set and import closure. The final theorem artifact contains receipts only, not final join/endpoint object files.

A new verified integration can authenticate and explicitly kernel-replay each original shard module, then strictly compile and kernel-replay all 89 joins, a minimally normalized endpoint, and the support adapter/contracts. For the endpoint, the historical warnings are precisely lines 45,47,...,79: the 18 unreflected-branch `change` tactics are redundant; reflected-branch changes are necessary. Keep this original source unchanged and record any derivative separately. Do not describe per-module `leanchecker --verbose` as a recursive `--fresh` replay; see `checker-semantics.md`.

## Files and reproduction

`artifacts.json` pins source, receipt and object artifact IDs/digests. `authentication.json` records exact observed counts and warning limits. `original/shards/*/checks.json` and `original/final/*` preserve the original receipt bytes and original endpoint. `source-partition.json` preserves the exact ordered twelve-way partition and final joins. `original/kernel/`, workflow and runtime sources preserve the instructions responsible for historical acceptance. Large source/object archives are referenced by immutable artifact IDs and digests rather than duplicated in this Git packet.

`audit_historical.py ZIP_DIRECTORY` verifies the source/receipt ZIPs named `ARTIFACT_NAME.zip`, rechecks every stored source and raw log digest, and emits the receipt summary. Download the 14 small source/receipt artifacts listed in `artifacts.json`; object ZIPs are intentionally excluded from this reproduction command. The raw historical compiler output hashes bind every original log, including warnings. `SHA256SUMS` binds all files in this packet except itself.
