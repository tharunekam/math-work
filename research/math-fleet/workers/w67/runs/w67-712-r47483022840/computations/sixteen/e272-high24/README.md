# E272 with at most 24 holes and a high maximum deletion

Consider a fifteen-point oriented tetrahedron-free template with 272 ordinary triples, at most 24 exceptional nonfork triples and at least 75 directed arcs. Every such template is ordinary-saturated by the previously verified H26 repair packet 68c488757c3dabdaeb17999ac4846e0d178c6c48. The earlier full E220-parent search excludes a maximum fourteen-point deletion of 220 through H26. This packet excludes a maximum deletion of 219.

## Complete directed parents

The complete ordinary E219 catalogue has 34,458 types. Filtering at H≤24 with no arc-count lower bound leaves exactly 5,581 types. The independent A0 filter matches the selected input byte for byte.

For every selected type, enumerate all orientations with at least 121 forks. The disjoint first-difference recursion covers every outgoing row assignment, including submaximal rows and singleton rows. The enumeration uses 76,516,508 recursive nodes and returns 1,793,257 assignments. Its uncompressed SHA-256 is 73b61b9db08bdfa830557a181ad939f54a201b6d53fe0ecb8213a98715c1a4ae. Per-type counts and the complete compressed row stream are included.

## Exact extension

Fix an oriented fourteen-point E219 parent. A new vertex must have ordinary degree 53, so its link omits exactly 38 of the 91 old pairs. An incoming set I and a disjoint outgoing set O specify every arc involving the new vertex. The forced omitted pairs number the sum of the old outgoing degrees over I plus binomial(|O|,2). Every other omitted pair creates one new hole.

The remaining hole budget is at most 24 minus the parent's hole count. Every old ordinary triple must meet an omitted pair. The restoration checker enumerates every I and O meeting the fork, arc and degree bounds, then branches on a missing pair of an uncovered old ordinary triple until the remaining hole budget is used. Ordinary saturation ensures that a genuine extension never needs an unnecessary omitted pair after every old triangle has already been covered.

The old-point omission caps incorporate the maximum-deletion condition and the hereditary fourteen-point hole bounds. Every induced fourteen-set has at most 30 blank pairs because the fifteen-point template has at least 75 arcs, so the earlier E218/H16 exclusion applies.

All eight complete lanes return zero children. The total search covers 9,033,948 incoming choices, 49,056,172 outgoing choices and 300,707,952 repair branches. Consequently every E272/H≤24/A≥75 template has maximum fourteen-point deletion exactly 218.

## Reproduction

Run python3 verify.py to check the immutable compressed data, every per-class row count, uniqueness within each class and the full native receipts. Add --replay to rebuild the kernels and repeat the unrestricted filter, complete directed enumeration and all restoration branches. The verification script streams large row data through gzip.

This is a native exhaustive-search certificate. Full Lean formalization of the finite enumeration remains pending. An earlier disk-full enumeration produced an incomplete stream. This packet uses the subsequent complete replay, whose input, row counts and zero-child receipts were checked.
