# Exact construction interface for the planar root

Candidate source SHA-256: 9d1af5c1c225ab1f7ce1eebc76d1074a058fd496764a86c1b6f777e2809a0385. Added 2026-12-04T22:19:11Z; awaiting pinned kernel check. The prior 238-declaration receipt remains the last clean result.

For any fixed real C>=1, the exact target is equivalent to the following construction obligation. For every epsilon>0 and every sufficiently large integer n, find m in [n,Cn] and two disjoint finite planar sets each of size at least m such that their complete cross-distance palette has at most epsilon*m/sqrt(log m) values. The two input sizes need not match. This criterion accepts witnesses on, for instance, a dyadic sequence by rounding n upward, but it does not mistake an arbitrarily sparse subsequence for all n.

The implication toward the target first trims each color independently to n. Then m/sqrt(log m) <= C n/sqrt(log n) for n>=2, since m>=n and m<=Cn. Starting with the witness coefficient epsilon/C gives the desired epsilon. Conversely the natural-valued infimum is attained in each cardinality: take two disjoint n-point sets from any 2n points, use nonemptiness of the set of feasible cardinalities and Nat.sInf_mem, and choose m=n. This also gives monotonicity of the true minimal cross-distance function.

The input sets and distances are the canonical upstream definitions and the left-hand side is the literal planar root type. No missing construction has been assumed in the source beyond the explicit right side of an equivalence. This is a proof interface, not a solution of the root. The latest proof notes give obstructions, not witnesses meeting this interface.
