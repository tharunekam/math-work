# Ten further anchor cases: at most one additional T in the tight all-A hyperplane

Scope: conditional Q=428 (8,4,20,5) ternary translation model, not MO 460505 itself. Input: four-classes.json from the 29 normal forms at 54459a617cbc2bedb6464336c6c930224752b8bf, SHA256 bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc. This extends the six excluded anchor cases in c4cbddafb169dd3e7ec63b14b70a6fad748b62c2; none of those six is counted here.

For each (row,p) below let H be the hyperplane defined by the seventh coordinate zero (form 729). It contains all five A and p. Retain the previous notation K, F, E(t), p-secants and ten fixed pair hosts. All 17 additional T must lie in the necessary domain derived from cap and mandatory A/p secant ownership. An inside T has all ten E(t) endpoints in H; an outside T has none. Thus the complete inside set T_H can be enumerated independently of the outside choices without assuming those choices exist. There are 11 or 14 inside candidates. For every subset check cap of K union {p} union T_H, disjoint E(t) for distinct t, no E(t) endpoint at a short, and no collision between p-secants and residual nonshort ownership. Drop if the union of projected F and E(T_H) exceeds 84.

Let f be the size of this forbidden projected union within H/<p>. The 37 disjoint projective anchor lines meet H/<p> in 37+3a points, where a are contained. This gives a <= floor((84-f)/3). If w is the exact known weight sum in H including p, the number of all contained hosts is c=(w-24)/3+|T_H|. Subtract the already fixed contained pair hosts and the bound for a. This gives a necessary lower bound r on new contained residual hosts.

A second lower bound uses the universal A. For each A, four fixed pair hosts use twelve of its 36 residual positive neighbours. Its eight single-A hosts use the remaining 24. If n_A of those 24 neighbours lie inside H, each contained single-A host uses three, and each noncontained single-A host uses at most one (the intersection line already includes A, and a cap has no three collinear points). Hence at least max(0,ceil((n_A-8)/2)) single-A hosts containing that A must be contained in H. Their counts add over the five A, since the pair hosts are already fixed.

Enumerate all four-point rosters from (K intersect H) union the inside candidate domain. A new host has at most one A and cannot have L unless it has an A, since every L's third residual host covers its remaining A-neighbour. Its projective span must have 13 points, exact known short roster, intersect each fixed host only in at most one common short, exclude p and p-K endpoints, and respect every known mandatory A-X secant. For an inside candidate t not in a roster, forbid choosing t if it lies in the host as a nonshort, if its p-secants intersect the host, or if an E(t) endpoint is in the host without its mandatory pair. Require the selected roster points to occur. Include the projected nonshorts of the proposed host in the capacity check f<=84. These conditions are all necessary. No assumption of sufficiency is made. The number of eligible rosters is an upper bound on how many new contained residual hosts exist, and the count of rosters containing A bounds the corresponding single-A requirement. In these ten cases those counts alone establish the claimed conclusion; the extra pairwise packing check in the Python implementation rejects no additional subset.

Exhaustive outcomes (masks index the sorted inside domain, zero-based). Columns: row, p, domain size, candidate rosters, cap/ownership rejected, fibre rejected, eligible subsets, host-count rejected, max available rosters, max surviving inside count, number surviving, surviving masks.

```
0 601 11 9 1950 27 71 64 2 1 7 0 4 8 16 32 128 1024
0 637 11 9 1950 27 71 64 2 1 7 0 4 8 16 32 64 1024
1 601 11 9 1950 27 71 64 2 1 7 0 4 8 16 32 128 1024
1 637 11 9 1950 27 71 64 2 1 7 0 4 8 16 32 64 1024
2 588 11 6 1964 21 63 59 1 1 4 0 128 512 1024
2 628 14 4 16253 48 83 78 1 1 5 0 2 4 16 8192
2 670 11 6 1964 21 63 59 1 1 4 0 8 16 512
3 588 11 6 1964 21 63 59 1 1 4 0 128 512 1024
3 628 14 4 16253 48 83 78 1 1 5 0 2 4 16 8192
3 670 11 6 1964 21 63 59 1 1 4 0 8 16 512
```

49,152 subsets: 48,162 fail cap/ownership, 288 fail fibre capacity, 648 fail host counts, 54 necessary inside subsets remain, each empty or singleton. Thus at least sixteen of the seventeen additional T must be outside H in each of these ten anchor cases. No anchor case is claimed fully excluded. Independent executed Python coordinate-array/set and C++ integer-coordinate/bitset implementations agree on the complete survivor masks and all counts. Python source SHA256 8d42674d1d1a227707c38d2b8e5bbbda48bdc6ce76fa1b9491e470b04cb24929, C++ source 2457d3ab1987e3ef46d5b2ae8b27050b76f90a235d7ad6ee38f70ddc64aff5a7. Python raw log c9debde9d0d426ad0292914a037a01a26a74a2f5c486678ca5b0f42b0472dd74. Normalized Python and C++ logs SHA256 7965f45a53c52318d3a0c6e013e08f47a32c8f5f5cf1addab2008d68cfd04bf9. Both complete executions exited zero and cmp exited zero. No deferred subsets. An unrelated exploratory whole-frame host packing timed out and is not a dependency. No root proof, Lean acceptance, signed case reservation, or upstream submission.
