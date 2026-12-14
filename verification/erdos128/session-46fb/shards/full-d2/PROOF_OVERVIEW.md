# Original D2 donor: mathematical proof overview

Session: sess-20261214-0605-46fb.

## Current scope and status

The complete exact certificate has 1,272 closed leaves and 1,271 binary branches, with no initial case assumption and no open region. Its generated Lean source is undergoing the [full verification run](https://github.com/tharunekam/math-work/actions/runs/49250059132), activated at 557df7a130380f9fa441082580f8239fcf2c6bf9. Generation and exact arithmetic replay are complete; this document does not assert that the pending full Lean assembly has passed.

The intended final declarations are:

```lean
E128Session46fb.D2FullResult.donor :
  W9061604VegaDonors.SparseOn true
    (W9061604VegaDonors.ImageRegion (2 : Fin 4))

E128Session46fb.D2FullResult.rows
```

The second declaration has exactly the original TwoRows parameters and conclusion for rows 1 and 4, with its donor premise discharged by the first declaration. These are components of the larger Erdős 128 development. The registered H2 and full conjecture require their separate integration and stock checker gates.

## Domain and normalization

Work on the original 14-coordinate D2 induced graph, with 33 unordered edges. The local labels represent original vertices 0 through 12 and 14. For nonnegative real weights w, let M be the sum of the weights. The generic proof is homogeneous and retains the zero-mass case.

The base linear system has exactly 23 rows:

- The 21 maximal independent-set bounds, each at most 2M/5.
- The original eight-vertex heavy core bound, at least M/2.
- The orientation inequality w(0) >= w(5).

The numerical base system uses the closed heavy-core inequality. This proves a stronger domain than the original strict heavy-core premise. The already checked D2Domain bridge derives these base constraints from the original donor hypotheses and transports the finite graph's ordered energy back to the original graph.

The orientation is removable. The checked Reflection module uses the involution
`![5,4,3,2,1,0,7,6,12,11,10,9,8,13]`.
It preserves the graph, occupied support, original heavy core, independent-set bounds and mass, while exchanging coordinates 0 and 5. Either a weight vector or its reflection has the required orientation. D2Domain.sparse_of_core invokes this argument; the final donor therefore has no orientation premise.

## A feasible half from two capacity inequalities

A half candidate consists of a mask I and a pivot p outside that mask. It takes all weights on I, no weights off I except at p, and takes the residual M/2 - sum(I) at p.

Two inequalities suffice for feasibility:

```
sum(I) <= M/2
M/2 <= sum(I) + w(p).
```

They imply coordinatewise 0 <= t <= w, while the construction has mass exactly M/2. Each leaf carries two exact linear-dual certificates per half candidate. Their nonnegative inequality multipliers and coordinate slacks, signed mass multiplier, and positive denominator are checked with integer arithmetic. The generic dual_sound and takeHalf_capacity lemmas prove the real inequalities from those checks. No floating-point optimization result is a proof premise.

## Why a leaf contains a low-energy half

A leaf supplies positively weighted feasible half candidates whose integer weights sum to a positive denominator d. Write H for the corresponding weighted sum of their ordered graph energies.

It also supplies products of nonnegative linear facets, squares of linear forms, and an entrywise nonnegative integer residual matrix R. The exact generic identity is

```
wᵀ R w = 3200 d M² - 50 P - 80000 S - 80000 H.
```

Here P is the weighted sum of facet products and S is the weighted sum of squares. Their weights are natural numbers. P and S are nonnegative on the leaf domain; wᵀ R w is nonnegative because w and every entry of R are nonnegative. Therefore

```
H <= d M² / 25.
```

Positive mixture selection now gives at least one feasible candidate with ordered energy at most M²/25. This is the exact existential proposition Compact.Good. For M = 1 it yields the original 1/25 energy bound.

Square normals are not added as system assumptions. They occur only inside squares, which are nonnegative for every real vector. Products use actual coordinate or signed system facets. This distinction is checked in both the arithmetic reviewers and the Lean representation.

The full packet contains 14,471 half candidates, 28,942 capacity duals, 98,320 product terms and 7,201 square terms. Independent exact rational reviewers checked all 249,312 matrix entries and, by a separate ordinary-monomial reconstruction, all 133,560 coefficients.

## Exhaustive semantic assembly

Each internal branch divides its current domain using a real linear inequality and its negation. The two closed children cover the parent, including their common boundary. D2Assemble.split_sound combines proofs of both children.

Each emitted leaf's system was independently matched against its complete signed path from the empty root. Every emitted branch proposition and both child references were matched against the exact packet tree. All 2,543 raw search records authenticated and reconstructed that same complete tree.

The 1,271 branches are assembled into 40 groups of at most 32 branch applications. The last theorem, Group0039.node01270, proves the root core. D2FullCommon.seedSystem is definitionally D2Domain.baseSystem: there is no extra starting cut. D2FullRoot.core is then passed directly to D2Domain.sparse_of_core, and the resulting donor discharges the original row-transfer premise.

## Formal execution and preserved evidence

The generated source archive is byte-bound by SHA256
`17f9171dd2bddccfb12dc7cd6ad219ac5a55dea2d1e171a0344a4c93a8c1238c`
and Git blob `0e7a438a4d1c127e6922d39426a65d34c72033de`.
It is committed at archive base `f1df7857205cbd7326bfcd2f5c56e11cb6ba00b4`.

The immutable source overlay is commit
`f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c`,
tree `f92fd0bb21e6f80529a1d83eb52ae81f64b833d5`.
Independent reconstruction preserved every unrelated entry of the base tree.

The frozen plan partitions the leaves into 24 disjoint shards of 53. Each shard requires 68 strict compilation/separate-kernel pairs and 404 exact named axiom audits. The final job authenticates the same-run union of 1,286 imported modules, then requires 44 new compilation/kernel pairs and 1,314 named audits. The complete planned workload is 1,676 pairs and 11,010 named audits. These are requirements until the actual raw receipts pass.

All jobs use the official Lean 4.33.1 release, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Named audits allow only propext, Classical.choice and Quot.sound.
The checker is a separate `leanchecker --verbose` process per checked module; no claim is made that every imported Mathlib object is freshly traversed for every invocation.

The accepted two-leaf prototype and literal guard smoke already exercise the same certificate semantics and original-energy transport. Full acceptance still requires every shard and the complete original donor/rows endpoint contracts. CURRENT_HANDOFF.json and the original receipt packets record the live result without weakening that gate.

## Attribution

The original donor framework and problem-specific graph/support development are W9061604/W160/W17. The generic compact certificate semantics are from session sess-20261211-2255-82f0; the dimension-14 adaptation is session sess-20261214-0603-1a4f. This session supplies the D2 exact certificate completion, reviewed source generation and assembly, domain/reflection connection, and verification evidence. Original authorship and comments are preserved.
