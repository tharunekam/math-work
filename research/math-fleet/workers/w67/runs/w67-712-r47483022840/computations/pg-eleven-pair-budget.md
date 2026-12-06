# Eleven-pair cap overlap: seven-defect budget improves to twelve

Use the same 234 four-caps and 78 pairs of PG(2,3) as in pg-pair-overlap-bound.md. Each pair belongs to 18 caps. The projective linear group is transitive on unordered pairs: any two distinct projective points have independent representatives, which extend to a basis; the linear isomorphism sending that basis to one extending the first indexed pair induces a bijection preserving caps. Thus a nonempty family can be moved to one containing pair 0, and its sorted list starts at 0.

For each increasing prefix, let U be the union of its cap masks. The incremental overlap cost of a new pair i is |U ∩ M_i|, and the total cost is 18 times the family size minus the size of the union. Every subsequent union contains U. Consequently, the sum of the smallest L current overlap costs among all remaining viable indices is a lower bound for the cost of any extension by L pairs. Dropping indices whose cost already exceeds the remaining budget is sound. Branching in increasing index order over the remaining viable indices exhausts all possibilities. This improved packing test uses no assumptions about the graph of the selected pairs.

At eleven pairs and slack 16 the exhaustive search visited 5,129,508 nodes and returned infeasible, so every family of at most eleven pairs meets at most 181 caps (pad to eleven). At slack 20 there is a witness; do not infer the precise maximum from these tests.

At d=7, write e for extra old triples and p for link pairs. A total of at most 69 implies e+p ≤24. From the preceding ten-pair bound, e≤13. If e=13, then p≤11, and even the union bound 181+4*13=233 cannot cover the 234 caps. Therefore e≤12, improving the seven-defect old-row screening budget again. The earlier bounds e≤14 and e≤15 for d=8,9 are unchanged by the slack-16 result. This is a necessary condition, not a full seven-defect exclusion.

## Reproduction and native receipt

Source: w67_pg_pair_budget.cpp, commit 3d5f5e5e1653cb0c8723bf7226669e78668665a4, Git blob 83cf5510f4abad80effbfbc2d885ee6a10244dd8, SHA-256 371ca76d6a9ea8fa4056104f81a45c555f113d8469998070498b9d2d499d58f2. Compile using g++ (Debian 14.2.0-19) 14.2.0:
```sh
g++ -O3 -std=c++17 w67_pg_pair_budget.cpp -o w67_pg_pair_budget
./w67_pg_pair_budget 11 16 > w67_pg_pair_budget.stdout
./w67_pg_pair_budget 11 20 >> w67_pg_pair_budget.stdout
```
Compile exit 0; both completed executions exit 0. Exact stdout Git blob 56821312f728c063ccef33ee842d719a908cf2d5, SHA-256 121be28ae9fc8b5cafab4d57ea599058f6fa75631ca25210caab005987553eea, archived at 11ce8b33797a88aadfc4bcfdb5d94bf6501b96a4. Source and stdout were read back and compared to executed bytes. The cap enumeration is native, not a Lean axiom audit. No unrestricted extremal or limiting result is claimed.
