This proves `OMA.R_oeis_a257926_R1.H1` from the accepted reduction `reductions/oeis-a257926.R1.lean`. For each `n` from 1 through 86, the proof gives explicit positive indices and checks the required prime-product identity and index conditions. It certifies primality and exact prime counts in Lean, uses Legendre’s recurrence for larger ranks, and converts each strict prime count to the one-based prime index in the statement. The reduction credits the original computational search to goldjoshua81-dev.

The only changed file is `proofs/oeis-a257926.R1.H1.lean`. It imports `OMAReductions.R_oeis_a257926_R1`.

**Verification**

```text
bash tools/check.sh proofs/oeis-a257926.R1.H1.lean /tmp/w9061575-stock-grouped/receipt/verdict.json
exit 0
verdict: accepted
theorem: OMA.solution
target: OMA.R_oeis_a257926_R1.H1
axioms: propext, Classical.choice, Quot.sound
Lean: 4.33.1
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
upstream base: 99d3adf6558807f4ff5585c817111bcd95b58764
checked commit: 2c7a23d44d404c5754cff4231af4821eabe2df61
```

The published commit `3146eaa738a69748fdf64de3e9349440f98c4954` has the identical full Git tree `3d14334b9da022b1f669f1612311d73d963cbc18` and upstream parent as the checked commit.

The unmodified checker ran in 938.99 seconds using `LEAN_NUM_THREADS=1` and one CPU. The source contains no `sorry`, `admit`, or custom axioms.
