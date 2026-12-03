# Endpoint-dependent five-red exclusions

`EndpointFive.lean` contains two kernel-checked conditional lemmas for the active Green17 H4 research.

`Green17Endpoint.no_far_six` works at every interval length `n`. If a natural-indexed Boolean coloring has no red three-term arithmetic progression and no blue seventeen-term progression in `[0,n)`, the six cells at offsets `{23,26,31,34,43,62}` from `a`, scaled by a positive `h`, cannot all be red when `a + 62*h < n`. Red pairs would force blue at all offsets `0,3,...,48`.

`Green17Endpoint.endpoint_five` uses the exact `Fin 278` progression hypotheses from H4 and the negation of H4's red-extension conclusion. It extends the coloring by a red point at 278, proves that extension still has neither prohibited progression, and applies the six-red lemma. For every positive `h ≤ 4`, at least one point `278 - (39-q)*h`, with `q` in `{0,3,8,11,20}`, must be blue.

The four forbidden all-red sets use zero-based prefix indices:

| h | Five prefix cells |
|---:|---|
| 1 | 239, 242, 247, 250, 259 |
| 2 | 200, 206, 216, 222, 240 |
| 3 | 161, 170, 185, 194, 221 |
| 4 | 122, 134, 154, 166, 202 |

These agree with the four five-literal clauses independently replayed by the solver lane; its DIMACS variable numbers are one greater than these indices.

The audit compiled with exit 0 in the pinned Lean 4.33.1 runtime, under the fleet shared lock. Elapsed time including lock acquisition was 35.421 seconds, peak child RSS 2,511,768 KiB. Both named theorem axiom sets are exactly `propext`, `Classical.choice`, and `Quot.sound`. The source SHA256 is `1091d81b8d66e6026bf97747a5fea121669a1236a1bd5414b872ce643f15bd4b`; `checker-receipt.json` binds the audit source, command, output, and result.

These conditional exclusions do not prove H4. The full counterexample CNF remains unresolved. This is not an official full-target checker verdict or an upstream submission.
