# Seven rungs suffice for the numerical completion test

Session sess-20261210-0059-a615. This test supersedes long periodic
strip enumeration. It does not depend on finding a cycle, on cyclic
symmetry breaking, or on the canonicality comparison in the longer test.

The local argument in strip.md only needs to be iterated six times.
Index heights within a rung by 0 through 4. In any six consecutive
rungs, all thirty vertices are distinct by the two short routes via
the rails. Thus rung 6 can intersect only rung 0. If height p of
rung 6 equals height q of rung 0, the two nonbacktracking walks give

    p + q + 6 ≥ 10,   8 − p − q + 6 ≥ 10.

So p+q=4. The endpoint alternatives (0,4) and (4,0) violate the
forced distance bound between opposite rails two indices apart.
For example x₆=y₀ would give a four-step walk from x₂ to y₀.

If (1,3) occurs, the two neighbors of the repeated vertex along the
old rung and its two along the new one cannot all be distinct in a
cubic graph. The only possible equality is (2,2), using the height
condition and endpoint exclusion. The same holds for (3,1).
Conversely if (2,2) occurs, at least one of (1,3) and (3,1) must occur.
Thus the possible overlaps are empty, the middle and one side, or
all three interior points in reverse order.

Build and run seven.cpp with g++ -O3 -std=c++17, arguments 7 5 400000.
Mode 5 disables canonicality comparisons. It bypasses the domain
propagator during construction of these four prefixes. It then calls
the remaining incidence search with the forced rail distances and
the perfect-root constraints. The two colors are numbered 0–34 and
35–69. The first rung is [0,35,1,36,2]. The discovery order on
the seventh rung visits heights 0,4,1,3,2.

```
15 36 1 35 16 prefix 7 17 15 states 115 over 0 solutions 0
15 36 1 50 16 prefix 7 17 16 states 19 over 0 solutions 0
15 50 1 35 16 prefix 7 17 16 states 20 over 0 solutions 0
15 50 17 51 16 prefix 7 18 17 states 4346 over 0 solutions 0
6 0 0 1 0
7 4 0 4 0
8 0 0 0 0
complete 5 visits 9 steps 0.592545 seconds
```

The four direct completion counts total 4,500. Every budget-overrun
counter and complete-model count was zero. The gap to an accepted
proof consists of the local geometry, overlap reduction and certified
exhaustive replay. The run alone does not close mask 4680.
