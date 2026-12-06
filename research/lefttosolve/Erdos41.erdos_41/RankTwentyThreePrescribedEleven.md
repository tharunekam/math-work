# Sharp rank-23 coefficient after eleven prescribed sites

For an increasing row of 23 nonnegative integers whose unordered triple sums are all distinct, assume the first eleven entries are `[0,6,14,23,47,68,120,252,324,540,725]`. The minimum of the largest ratio `a_i/i^3`, with ranks numbered from 1, is **13041/10648**. Rank 22 is tight on the attaining row

```text
[0,6,14,23,47,68,120,252,324,540,725,1325,1772,2979,4063,4948,5425,7041,7476,9305,11208,13041,13966]
```

The row has 2,300 distinct unordered triple sums when repeated indices are allowed. It also gives this unrestricted upper bound, since the unrestricted optimization accepts every admissible prescribed-prefix row.

## Exhaustion of the smaller prices

A strict competitor must have twelfth entry at most 2116 and must extend the initial eleven sites without a repeated triple sum. Independent direct enumeration leaves exactly 435 eligible twelfth entries. Every one has a completed exhaustive suffix receipt at the claimed coefficient or a larger one. The selected nonoverlapping roots account for 1,075,102,564 node visits. A looser strict search rules out a competitor against the smaller final price as well. The coverage replay selects one complete receipt for each twelfth entry, even where earlier searches overlapped.

The numerical lower bound is a native finite exhaustion. The attaining row has a separate Lean certificate in `TwentyThree13041Upper.lean`. The exhaustion uses the strict insertion rule for the cubically constrained search with a signed bit mask. Its update has a separate formal soundness argument on the research branch.

The exact source snapshot for the native receipts is `07004ccc1511fb7d6ea225bd333e3f2fa7982e2e`. From the project directory containing the verifier, run

```sh
node rank23_deadline_coverage.mjs rank23-eleven-exact.json
```

The verifier reconstructs the full eligible set from ordinary unsimplified triple sums, checks the attaining row, loads each branch input from the recorded Git snapshot and checks the saved coverage against the reconstruction. The manifest lists the individual input files, cutoffs and visit counts.
