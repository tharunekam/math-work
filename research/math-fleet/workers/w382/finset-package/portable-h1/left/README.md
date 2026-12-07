# Physical 21-point left-half coverage

`LeftTwentyOneStandalone.lean` contains the complete generic left side, under the same upstream `R2` import as the H1 child. It uses the 23-site physical row and cardinality truth columns to compute its own suffix pools. The 22-site prefix search tests internal and crossing progressions. There are seven exhaustive and disjoint suffix ranks, 8 through 14.

The integration interface is `Erdos142Interval90.LeftTwentyOne.covers`. Given `Free s 90`, `count s 0 45 = 21`, and a Boolean predicate `test`, supply:

1. A continuation proof `∀ w, Known s w → test w = true → P`.
2. Seven closed checks, `∀ k, 8 ≤ k → k ≤ 14 → checkRank test k = true`.

The result is `P`. A single Boolean `checkAll` and theorem `all_covers` are also available. For assembly into a larger self-contained source, take the namespace body from the standalone or use the two modular Lean files after the original H2 `PackedLeftVisit` dependency. The standalone excludes the H2 right search.

Run `node reproduce.mjs` to regenerate all 8,281,508 physical lefts, reject duplicates, and check the sorted u64le digest. The native script also checks the population and all fourteen possible four-term progression steps in every emitted left word. The source and native receipt here cover the generic H1 left enumeration. Stock verification of the Lean diagnostic and the seven closed checks for the eventual right predicate are separate receipts.
