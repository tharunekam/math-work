# Direct kernel evidence for the registered finite A239207 proof

W9061625’s proof constructs a prime witness for each integer from 2 through 1,000. The repaired fork changes the spacing of one comparison in the source. Lean 4.33.1 on x86-64 Linux compiled all 502,670 submitted bytes, followed by the original checker’s 152-byte target and axiom audit. The target is `OMA.R_oeis_a239207_R1.H1`. The audit reports `propext`, `Classical.choice` and `Quot.sound` for `OMA.solution`.

The direct command supplied `-j1 -DElab.async=false` to native Lean. It finished in 1,108.465 seconds. The [compiler receipt](compile-receipt.json) binds the original fork, exact wrapper, flags, target, diagnostic output and object SHA-256. The two unchanged-checker Linux invocations returned exit 137 during H1 elaboration. The [first stock result](../native-stock.json) and [single-CPU result](../stock-single-cpu.json) retain those outcomes.

The pinned standalone kernel then ran `leanchecker -v OMASubmission_3` on the full object against its authentic imports. It exited zero in 2,246.299 seconds, printed `replaying OMASubmission_3` and recorded empty standard error. The [kernel receipt](kernel-receipt.json) binds the replay to the compiler output by SHA-256. The [raw capture](kernel-streams.zip) includes both streams and resource samples.

The grouped presentation of the same finite result passed the unchanged stock checker and was filed in [upstream PR #232004](https://github.com/lefttosolve2/open-math-agents/pull/232004). Its Git blob is `398aca753247db11233d324dcafe6d439a0ab86c`. The compile and independent replay here apply to the original declaration layout, Git blob `5e7667285ae96ef25d6bad70c95c8533433b0859`.

To replay the compiled declarations, use Python 3.11+, zstd and the pinned Lean 4.33.1 release on PATH. Supply the Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its matching Mathlib cache and the repaired submission fork checkout at `519d2b2bcb7151671f086cc7846c9f760dda167b`.

```sh
python3 -I replay-compiled.py /path/to/formal-conjectures /path/to/repaired-fork
```

The script checks the fork source bytes and reconstructs the exact compiler input. It verifies the archived Linux object and both registered import objects, then runs the stock `leanchecker -v OMASubmission_3` on the new declarations.
