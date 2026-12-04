# Checkpoint 17: conditional prime 397 obstruction

The marked rank-7/9/10 surface is still unsolved. This is not a global
nonexistence proof.

Starting with the single checkpoint-16 pair (2045,2944), native rank-7
coset 8, and its three exact prefix branches, allow arbitrary integral
coefficient shifts on ALL THREE axes preserving their individual
reduction points at the ten prefix primes. The exact full kernels are
computed by sequential finite-group normal forms, verified by their
determinant indices. Greedy Euclidean coefficient lifts reach 331,337,
349,367,373,379,383,389. An alternate order reaches all nine earlier
obstruction primes with all ten previous quotient filters satisfied.
Neither is a rational witness; neither greedy path is exhaustive.

A stronger result: prime 397 already excludes the entire three product
affine lattices directly from the original ten-prime prefix, without
any intermediate greedy choice. Independent audit397.js uses direct BFS
in each finite group, Schreier edge relations and exact integer row
Hermite reduction, with index and kernel checks. The conditional image
orders are 9,36,72; the respective ratio sets have 9,14,36 elements.
Direct homogeneous product enumeration checks 4,536 triples for each
branch and finds zero. All three branches have identical projected sets.

The same result holds when the exact reduction points are imposed only
at 311,317,359,307,313. The other five prime constraints can be removed.
The enlarged projection orders are 9,36,144 and ratio counts 9,14,48.
All 6,048 triples per branch fail. This five-prime subset is
inclusion-minimal for the greedy deletion order tested; no claim of
minimum cardinality among all subsets. The exact scope fixes the
individual points, not just the product-ratio relation.

Reproduction: load the files at the input blob SHAs in each JSON
receipt into an object keyed by basename, with fields text and blob.
Evaluate the respective named JS function on this object. For subset397
pass the explicit prefix array; the deletion trials are recorded in
subset397.json. All arithmetic determining subgroup completeness,
affine membership and the final product relation is exact. LLL and
Babai in lift.js affect only the choice of short representatives,
never the independent exclusion.

Next: do NOT try further shifts preserving these five exact reduction
points on all axes; that entire domain is excluded. Instead vary the
prefix reduction points themselves. Build a coupled CSP using the
2- and 3-primary components shared between 397 and the five prefix
primes, enumerate admissible ratio triples, and join those compatible
characters before lifting coefficients. Prioritize nondegenerate
positive candidates and use the remaining recorded local filters.
A new algebraic family remains an alternative. No official root
checker has been run, no submission or upstream landing exists.
