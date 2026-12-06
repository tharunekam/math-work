# Erdős 711(i) research checkpoint

The claim is IN_PROGRESS. The target is a uniform n^(1+o(1)) upper bound for all starting positions in the open-interval predicate Erdos711.HasDivisibleDistinctTuple. No root proof or root submission is recorded here.

## Mathematical checkpoints

- The unrestricted finite computations are in ../exact-results.json and ../hall_search.cpp. To reproduce an exact value F(n)=L, check that W=L−1 admits a matching in every translate and W=L−2 has an explicit deficient family. W is the number of integer slots.
- kernel/ and the dated receipts distinguish formal lower certificates from the exhaustive C++ upper results. The base twenty-row construction forces length at least 1489 already at order 398. Dilated398.lean restricts a candidate tuple to multiples of k and scales back to order 398, giving a uniform explicit lower bound at a specified bad translate for all n≥398.
- period-mean.md proves a shift-average estimate and a necessary lower bound on the lcm of every exceptional family. PeriodTail.lean proves the finite double-counting implication used by that argument. The moment-bound encoding and its asymptotic optimization have written proofs.
- separated-rows/ contains a positive uniform matching theorem for an infinite family. Its sharp width is attained in every family member. short-obstructions/ contains the exact extremum for six rows, an independent finite search, and restrictions on the size of an obstruction in consecutive blocks.
- The twenty-row affine lifting is in ../affine-three-level.md. The stronger bound F(n)≥4n−1827 for every positive n is proved in short-obstructions/uniform-four.md using 24 translated families and two independent exhaustive replays of the full residue period. The two explicit seven-row families at orders divisible by three are in seven-consecutive.md.

## Remaining uniform upper-bound question

For each fixed ε>0 and every large n, one must exclude a deficient family D for every residue m modulo lcm(1,…,n), with n·ceil(n^ε) slots (constant slack can be absorbed into ε). The period argument bounds the density of exceptional translates. A single exceptional congruence class still matters for the target. A productive next step is to combine the lower bound on lcm(D) from the moment argument with constraints among row differences or the separated-rows construction. The bound in separated-rows/packed-cycles.md forces linearly many row-disjoint short CRT-compatible relations in a deficient family. Existing upstream reductions also isolate a hard large-prime regime.

The historical W116 Erdős 107 packet was blocked for the earlier exact-parent upstream PR 206831. See ../w116/PR-206831-DISPOSITION.json and central registry commit ecf048554f8e44e1424d43b730910cddf0481578. A completed internal recheck would not displace that priority decision.
