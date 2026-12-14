# Independent review of original row 646

The static review passes for the exact original table position 20,
width 6553, packed test, and search closure. The candidate retains all
three original unparameterized theorem types. The independent contract
restates those types using original definitions and the full packed literal.
This source review is not a compiler, kernel, or stock-checker verdict.

The original source is pinned to `61fa3e91347285df3e135ed9ecc204f34b9a0f56` by SHA-256 and
Git blob ID. Three unchanged dependencies are separately pinned. Every
candidate source matches the generated manifest. No candidate-defined alias
or hypothesis is used as the expected external theorem type.

Independent decoding gives 619 actions with histogram {0: 55, 1: 223, 8: 341}.
The certificate cutoff is `2^56 = 72057594037927936`. The initial search
depth remains 55, from the original exponent 53 plus two; it is not replaced
by the certificate cutoff exponent. Initial state fields are exactly lower
bound 2048, tags `[31, 223, 607]`, and fraction `1/1`.

All 21 literal Lean cursors were parsed independently and compared
field by field with the untrusted trace. The 20 segment targets
connect adjacent cursors in order with fuel 32 and the original configuration,
filter, and cutoff. The final residual chain uses every segment exactly in
order and ends at the literal `([], 0)`. The last segment consumes
11 actions and leaves
21 units of unused fuel after the pending list
is empty. The initial and cutoff bridges preserve the original packed input.
All four original configuration requirements remain explicit proofs.

The generator supplies data, not proofs. A changed cursor must satisfy the
later kernel-checked segment equality. Acceptance still requires the frozen
runner's strict clean build, all-module native replay, exact named recursive
axiom allowlist, and final source/runtime rechecks. No complete H3 result,
upstream publication, or merge is inferred.
