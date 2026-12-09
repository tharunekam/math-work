# A complete candidate with 101 direct resolution chains

The final source targets the same registered fifteen-label H2 statement as the frozen V6 candidate. It has **522,886 UTF-8 bytes**, including the final newline, with **1,402 bytes** available under the 524,288-byte limit. Its SHA-256 is `9dc0a4b2b8a3b3e4de4b8fd0a75a7db2e663d9bf90a9dbb618cd30065799403f` and its Git blob is `1a3aa2219b5107c50d3250f73a970304d3cea47d`. The local Lean compiler was offline when this version was assembled. No hosted stock run or Lean acceptance is recorded for this source.

The search implementation, row generator, selection mask, classifier, units, all branch data, and registered target remain byte-identical to V6. The replacement inserts a table into the last namespace and changes two source spans. For the 101 cases with no decisions, a direct singleton resolution step references the selected database and its 14 sign units. The other 889 cases call the original search with the same raw rows, units and branch literals. In both paths the modified predicate requires the final replayed clause to be empty. The conditional proof applies the existing theorem `Fleet107.refute` directly to that database, trace, and final index.

The direct chains occupy 9,931 bytes of Lean definitions. They use 32 distinct parent lists with 2,360 stored parent references. The 101 uses expand to 3,284 parent references. An independent verifier checked all 101 sign words, expanded lists, and all 889 absent cases against the frozen source. The bit-mask excludes an absent case in a single test. A present case takes at most seven binary-search comparisons to find its list. The full source grew by 10,221 bytes after integration.

Every one of the 990 instructions to produce an empty clause was replayed independently. The 101 direct cases used 3,183 resolution steps, the remaining 889 cases used 4,954,252, and the total was 4,957,435. The alternative avoids initializing the search for 101 cases and takes four more resolution steps than the earlier source. Its effect on Lean elaboration time is unmeasured.

From this directory, reproduce the candidate and verify its bytes with:

```sh
node build.mjs
```

Use `node build.mjs --write` to regenerate the proof file. To regenerate the compact declarations alone, run:

```sh
node compact-unit-chains.mjs ../packed-unit-cases/PackedUnitCases.lean ../final-candidate/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean CompactParents.lean.inc
```

[Registered proof candidate](proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean) · [Independent hybrid replay](hybrid-replay.json) · [Original 990-case replay](../numeric-replay/frozen-cases-replay.json) · [Original-source official stock run](https://github.com/tharunekam/math-work/actions/runs/48202985315).
