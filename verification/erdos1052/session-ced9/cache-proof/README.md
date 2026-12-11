# Exact finite-cache bridge

Session `sess-20261211-2240-ced9`, 2026-12-11. This checkpoint proves the generic finite-cache replacement used to accelerate the existing H3 verifier. It is not a completed H3 proof.

`BaseThreeCache.cachedPower_eq` proves that a validated packed cache returns exactly the original base-three modular-power test. A hit requires the positive input to equal the stored key, so hash collisions cannot produce a false result. Empty entries, unmatched keys and degenerate indexing parameters fall back to the original test. `filter_eq` and `test_eq` transport this identity to the full original filter and row verifier, without changing the registered mathematical assumptions or the Boolean being checked.

The source of record is `lemmas/E1052H3Ced9/Computation/BaseThreeCache.lean`, SHA-256 `e1104ec5a0dee6fec4a3a80c3e4b8f5f829eea7859df67cf8234e9d322161b2d`. The strict compiler and independent `leanchecker -v BaseThreeCache` both exited zero. The exact commands, source/object identities, complete streams and all three named axiom reports are in `accepted/receipt.json`. The two equality exports use only `propext` and `Quot.sound`; the function identity also uses `Classical.choice` as recorded in the raw report. No additional axiom was introduced.

Replay with Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:

```sh
python3 verification/erdos1052/session-ced9/cache-proof/replay.py \
  --input-dir /path/to/authenticated-two-cell-input \
  --source lemmas/E1052H3Ced9/Computation/BaseThreeCache.lean \
  --output-dir /path/to/new-receipts
```

The input directory is reconstructed from the three immutable `native.tar.gz.part-*` files and `receipt.json` in `verification/erdos1052/session-e6b4/h3/split-48455811204/two-cells/`. Its `PureNumericDefault.lean` and object hashes are checked against that original receipt before compilation. Preserve the original witeg4, d425, 53e6, 58f9, e6b4 and all inherited source credits. This session adds only the exact cache bridge and its fresh verification.

The ordinary 11621 cache pilot checks 173 distinct entries for 1,203 base-three queries, but reduces the measured row time only from 8.00 to 6.21 seconds. This is a partial optimization, not sufficient evidence for full stock-checker feasibility. The original 783 ordinary and 72 six-hole tests remain outstanding in this checkpoint. The native whole-table profiling run and a separate shared terminal-power cache are in progress.
