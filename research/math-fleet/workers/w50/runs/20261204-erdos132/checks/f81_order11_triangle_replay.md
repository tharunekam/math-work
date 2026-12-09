# Independent full triangle-branch replay at orders 11 and 12

Scope: independent characteristic-three support on W50, not a canonical root proof. Parent b124262e8acd9c2a0163f0501dc0d8a741b0548b. Maintain its exact hypotheses: discrete characteristic-three valuation, integral split chart after allowed unramified extension, nonzero distances reducing injectively to normalized F9* (or a subset), unit reference Gram determinant. In the norm plane a monochromatic triangle reduces to 0,1,2 after normalization; in characteristic 3 the unique equilateral completion has both split coordinates equal to 2. The physical equilateral triangle requires s²=-3. The full rank prefix obstruction and the two nullity-one second-order obstructions from the parent apply verbatim at every smaller order. No new valuation existence claim.

The independently executed source triangle_reverse_pivot_replay.cpp (commit 1196b9dd5e90e7c7882f82810ac8c8a743f1a245) uses polynomial coefficient convolution rather than nested tower multiplication, reverse pivots, increasing candidate order and direct rollback of newly inserted rows. It enumerates every subset containing 0,1,2 up to the target order unless a full-active-column-rank prefix already rules out its lift. A prefix need not realize all eight colors: only columns for realized colors enter the rank test. The homogeneous system never has an inconsistent row. Every retained terminal has nullity one, and the exact two second-order tests of the parent exclude each. Enumeration direction changes which prefixes become rigid first, so terminal counts need not equal the previous descending-order search. In particular 104 rather than 96 order-12 leaves are independently tested, with zero survivors. This is an independent full coverage replay, not merely a replay of the earlier 96 leaves.

At order 11 the same algorithm rules out all triangle-containing norm-plane sets. Any larger triangle-containing set has an 11-point subset containing that triangle. Consequently the conditional upper bound of this branch improves from 11 to 10, but the cap branch remains bounded by 11, so the overall conditional bound stays 11. The rational plane remains bounded by 9. Neither result is Lean kernel-certified. The common underlying pruning and second-order mathematical arguments still require formalization.

Reproduction (locally completed, both exit 0):
```
g++ -O3 -std=c++17 -DORDER=12 triangle_reverse_pivot_replay.cpp -o /tmp/w50_12
g++ -O3 -std=c++17 -DORDER=11 triangle_reverse_pivot_replay.cpp -o /tmp/w50_11
/tmp/w50_12
/tmp/w50_11
```

Exact output:
```
order 12 rejects 4165129 leaves 104 early 32 second 72 earlypass 0 secondpass 0 nonrigid 0
nullities 1:104
nodes 1 70 2485 50244 83030 56890 24159 3748 966 104
order 11 rejects 4353044 leaves 1008 early 336 second 672 earlypass 0 secondpass 0 nonrigid 0
nullities 1:1008
nodes 1 71 2556 52517 87003 60732 25377 3857 1008
```

Source SHA256 e692e57325cd870f10fb3bd6de45a84a4acd5359e093f47dff2835920d4f3323, Git blob 441a0967d2ae0a72ec3addb83aa502b1d4b846e7 verified remotely. Order 11 stdout SHA256 a4bff24b67ffbe1a47a74b9f6f5b0113dc6a57875bd08e54243db55dd0489418; order 12 stdout SHA256 7b8dc9406e5587617294809c25a3af7eada785ac8d0c7e5c268d79357bb36df3.

Ownership: current operations registry blob e0e418d49744403a651ef0612c68ef947e99efd3 protects generation 3 through 2026-12-09T05:09:22Z, checkpoint f247d82baf853bcdded9abe9b86ef1105710c000. Legacy registry blob e25c4a4e52e82a31bdee050509e23ccf631862fd has no matching W50 record. Foreground STATE blob 4ee705a54e7fd52c66a1cc376d248899f4013642 inspected. No shared state or ownership mutation.

Canonical main 21653f2f1590315550ff67fe0644a255996734e4 and submission fork 56d4f33ca5310691fb9d46b5f901717d4a4bc014 root proof exact lookups 404. Compared from parent checkpoint: 643 upstream and 739 fork commits, both truncated to 300 paths. Returned upstream changes include modified proofs/erdos-132.R1.H1.R1.H3.lean and added proofs/erdos-132.R3.H2.R1.H3.lean; fork includes modified former. Public root remains open. All-author title search returned 23 results, none exact root title; not a full path-level PR audit. Signed endpoints inaccessible. W116 reservation and five-file manifest read, publisher intake no matching record, competing PR #206831 live open and exact parent path verified. No filing attempted; no duplicate. Individual W116 source/archive bytes not rehashed. Algebraic-integer provider 47717898983 success, evidence gates 48190538413, 48190538104, 48167687532, 48134849516, 48158284758 queued. Foreground original-interface jobs 48201608449, 48208899411 show cancelled older jobs and queued replacements. No native diagnostics yet. Local Lean and direct git network unavailable.
