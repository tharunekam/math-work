# Original E1052 packet 736 — proved and released

Session `sess-20261214-0607-026b`; atomic claim `e484f74ef691599648283cd64ad4d6520896d086`.

## Exact scope

This packet owns only the original ordinary cell at table index 640, base 19853, exponent 53: packet 736. Its unchanged certificate and three original theorem statements come from commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56`, file `lemmas/E1052H3Ced9/remaining/CellOrdinary19853.lean`, blob `db1ea806ca9eb0a092a57842a5d474560df53565`.

The required conclusions are the exact original table position, original packed test equal to true, and `(searchMode 19853 53 .ordinary).unresolved = 0`. The independent `review/ExpectedTypes736.lean` spells out all three literal types, including the entire certificate, with no additional premises. Original Witeg/d425/324f/ced9/f2f3 contributions and 7a76's segmentation method retain their attribution.

## Construction and verification

The untrusted generator preserves every pending state, depth, rational field and residual instruction code. The fixed certificate has 933 encoded actions; the verified decomposition uses 30 fuel-32 segments and 31 complete boundaries, finishing only at `([], 0)`. The generated Lean files proved all 30 exact transitions and composed the original test and semantic closure.

The canonical verifier is byte-identical to the accepted 7a76 verifier. The complete gate comprises 36 modules, 53 named axiom reports and 75 commands. Source compilation uses `--trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`, requires empty ordinary diagnostic streams, and is followed by a separate native target replay. The gate permits only `propext`, `Classical.choice` and `Quot.sound`; it binds the exact source/runtime bytes before and after execution and preserves command arguments, environment, working directory, UTC timestamps, exits, raw streams and sampled resource use. Limits remain 3500 MiB RSS and 300 seconds per command. Target replay is used; this is not a fresh replay of every imported module. No Mathlib module is imported.

## Exact runtime and failed attempt

The Lean 4.33.1 compiler and checker are authenticated against the official release archive. The restored runtime uses the exact accepted row-607 manifest: SHA-256 `58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a`, 3811 entries, 654979736 regular-file bytes and nine symlinks.

Run [49232943975](https://github.com/tharunekam/math-work/actions/runs/49232943975) failed during its first dependency compilation because the earlier reduced runtime omitted Init IR signature companions. Its complete archive and actual error streams are preserved. The original Lean inputs, certificate, verifier and resource limits were not changed to conceal that failure. Commit `115c70428c16f34586348a56d528a282508babb5` restores the byte-exact accepted runtime; corrected run [49236366783](https://github.com/tharunekam/math-work/actions/runs/49236366783) passed all 75 canonical commands. The complete Git archive was independently authenticated with exit 0.

## Publication and independent authentication

The hosted publisher first commits only this session's generated candidates, checks the current claim, pulls with rebase before each nonforced push, and fetches immediately afterward. The source manifest binds all 36 modules and the original target input to the resulting immutable candidate commit. The publisher preserves complete passing or failing evidence without marking the scope proved.

The separate `authentication/authenticate.py` is a standard-library archive reader. Its independently reviewed checks cover the exact executed workflow and scripts, source and Git bindings, raw command records, native object headers, literal theorem contracts and named axiom reports. It does not execute archived programs or rerun Lean. Its companion `lean-module.cpp` is the pinned official serializer source used to interpret native object headers. The actual native run and subsequent independent archive authentication both passed. This exact row is now proved and released.

Local execution recovered on December 14 after the initial outage. Native Git reads work; its push command has no credential. Coordinator writes therefore use the authorized GitHub connector with a fresh expected-head update and immediate readback, after native pull/rebase. No peer proof or ownership is replaced.

This packet does not assert completion of all 922 cells, the full H3 obligation, the registered problem, a stock-checker verdict, an upstream PR, a merge or leaderboard credit.

## Completed evidence

The verified source commit is `982562a5ba0e0177f5d725635c478df2dbf423d6`; the original complete evidence commit is `3e576223b33d44bab66c4722d20b04ee21719301`. The 7,630,862-byte Git archive has SHA-256 `2a89f0ffe9588f67db5b424ba640d8ab7447f764cae5c0ea248f8638dc9db2a6`. It contains all 387 regular files across 410 tar members, including original command streams and native objects. The independent report has SHA-256 `bbb0984b044ac863bcd4cd9fae586d27d36dc5ef5795dbdcf4a7f165c630e4fb`.

All 75 verification commands exited 0. The slowest command took 10.814 seconds and the largest sampled process-group RSS was 975,593,472 bytes, within the unchanged limits. The 53 named axiom reports contain only the permitted standard axioms. These are genuine proofs with zero placeholders or custom axioms; the accepted and closed theorems retain their standard logical axioms.

See `COMPLETED.md`, `completion.json`, and `runs/49236366783-1/independent/` for the exact theorem mapping, API metadata, complete command, raw authentication streams and detailed report. Upstream main `72d818b89aabbf44cda3787fc7c941d319a81f23` still pins formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; this closure imports only Init.
