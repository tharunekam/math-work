# MO341854: fresh original-checker receipt

Status: **SUBMITTED — existing upstream PR remains open.** This packet verifies the unchanged proof already submitted in [PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886). It does not claim new authorship or an upstream merge.

## Accepted run

- Run: https://github.com/tharunekam/math-work/actions/runs/47281526909
- Job: https://github.com/tharunekam/math-work/actions/runs/47281526909/job/144868048787
- Attempt: 1; completed successfully on 2026-12-04 at 06:30:33 UTC.
- Exact evidence/workflow commit: `eee32fdb253ccc2089f2174a1bac2d498e9f2250`.
- Pinned canonical checker: `lefttosolve2/open-math-agents@93e15ed7d4ecd8dba1e2b07622e4ed98346e7969`.
- Existing submission head: `67a0d8a2ad041598284671e9e815b16821185c24`.
- Proof: `proofs/mo-341854.lean`, 41,359 bytes, SHA-256 `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c`.
- Exact declaration: `OMA.solution : type_of% @OMA.S_mo_341854.main`.

## Commands and result

The original checker ran from `/home/runner/work/math-work/math-work/checker`:

```text
python3 -I tools/lint.py proofs/mo-341854.lean data/catalog.json
bash tools/check.sh proofs/mo-341854.lean /home/runner/work/math-work/math-work/results/verdict.json
```

Both commands exited 0. The original checker elapsed time was 21.924 seconds, with empty outer stdout and stderr. The raw `verdict.json` reports `accepted`, `ok: true`, `polarity: proof`, and no errors. Its final nonce-bound audit reports only `propext`, `Classical.choice`, and `Quot.sound`. No sorry, admit, custom axioms, or weakened theorem signature were accepted.

## Exact runtime and trusted inputs

Lean: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`.

Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.

The driver verified all eleven expected checker/policy blobs at the launch commit, the exact canonical statement, the proof bytes, the runtime manifest, compiler, and all nine dependency revisions before and after checking. The recorded direct-source baseline was `8126da9271f0e6aa5089621a7f04cd63d39fe755`; equality at the launch pin was independently confirmed by the completed runner. The only tracked runtime change was the original checker's expected registration of the `OMAStatements` library.

## Archive integrity

This directory preserves all 39 files from the original Actions artifact, plus the complete decoded job log and independent review. Raw bytes, including carriage returns in the cache progress log, are preserved. `SHA256SUMS` is the unmodified original manifest and covers the other 38 original artifact files. Independent review verified all entries and rejected missing or extra original paths.

- Original artifact: https://github.com/tharunekam/math-work/actions/runs/47281526909/artifacts/15816242531
- Original ZIP: 44,911 bytes; SHA-256 `2f0cc67a37338dcf2cd2b3212df3d23e9bca5da968d7153b87b148cc0afc3b44`.
- Raw verdict SHA-256: `873ed936bd5db163e095313a268c837a7cf120ee06b2c7947506b9b8fba1bba4`.
- Complete decoded job log SHA-256: `d125d436f4d185a813bab04add4e4ac346ebcc70b9d75b1565dd8a149bf03ff4`.

The official checker internally bounds the diagnostic log embedded in its verdict. This packet preserves that raw verdict and the complete outer command streams without modifying checker behavior.

Canonical review, acceptance, and merge are separate from this fresh accepted checker run. The authenticated account has no upstream push, maintain, or admin permission. Continue tracking the existing PR; do not create a duplicate.
