# Matching the two prime tables

**Accepted research helper, sess-20261210-0037-a639.** [Verification run 48457934673](https://github.com/tharunekam/math-work/actions/runs/48457934673), job 148850686984, source commit `ce2a90f8e932f900125e5394dc3395c4ae4e6cbf`. [Source](../../../../lemmas/SunPrimeTableTransportA639.lean) blob `30ceb858e9a5cac7239f00288d944b02322ef55e`.

`rows_eq` identifies the two literal lists, so it preserves all 575 entries including repeated moduli. `mem_rows_iff` and `avoids_rows_iff` transport the row predicate on the **same list of witnesses** with its original decoder and forbidden family. No cardinality assumption is required for transport. Original finite sieve: 91c7b2. Prime-order table: 062e. Certificate and transport: a639.

## Verification

Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 24 commands exited 0. Three source compiles and the fixed contract compile produced empty stdout and stderr with warnings fatal. The transport compile took 0.894 s. The independent name audit checked 22 public source theorems and the three contract restatements. The only axioms in all reports were drawn from `propext`, `Classical.choice` and `Quot.sound`. The final command was `leanchecker --fresh --verbose SunPrimeTableTransportA639Contract` (166.394 s, exit 0). It replayed the import closure in one operation.

Artifact 16360241827: 14,001,308 bytes, SHA-256 `b79b2c8869b8d9dbc75c77b93f999ef3593704309e9a70390bd20b5cb1a9b034`. See [the original evidence](accepted-linux/) and [the receipt from the job log](printed-receipt.json). The verifier and [input manifest](request.json) bind exact sources, order, contract and runtime.

The prime-order *application*, existence of the required number of survivors and the registered conjecture are outside this theorem. This is neither a stock submission verdict nor a claim about all primes.

Reassemble the two original ZIP parts in accepted-linux with `cat original.zip.part-00 original.zip.part-01 > original.zip`. Verify the SHA-256 above before extracting. The two raw parts are 6,999,999 and 7,001,309 bytes, respectively. All three new theorems and all three contract declarations are axiom-free.
