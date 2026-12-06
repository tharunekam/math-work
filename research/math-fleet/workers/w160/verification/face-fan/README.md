# Exact coverage of the ten-class heavy polytope

The weight vector has ten coordinates. The stored integer vertex coordinates have sum 60. The 24 homogeneous inequalities include all ten coordinate inequalities. The conclusion of this packet is that every vector of sum 60 satisfying these inequalities is in the convex hull of at least one of the 1,006 simplices in the archived triangulation. Rescaling gives the same statement with vertex and total mass normalized to one.

## Node certificate

At each face we retain a set of vertices, its linear rank, and one of two certificates. At an internal node, each facet form is a named global inequality, and the node has a specified apex vertex. Every global inequality, restricted to the linear span of the node vertices, is a nonnegative rational linear combination of the facet forms. The checker multiplies by a positive integer denominator and tests equality at every node vertex. Linearity extends each equality to their span.

For each facet which is positive at the apex, a child is supplied. All its vertices lie on the zero hyperplane of that facet and are vertices of the parent. Its rank is exactly one less than its parent's. Since the facet form is nonzero on the parent span, the child span is exactly its kernel there. The tests use fraction-free integer elimination.

A terminal node is a linearly independent set of vertices. Every vertex has a named global inequality that is positive there and zero on every other vertex of that node. At the full node the span has rank ten.

## Why the certificate covers every real point

Fix a vector `w` in the span of a node which satisfies the global inequalities. We prove that it is a nonnegative linear combination of the vertices of one output simplex. At a terminal node use its unique linear expansion. Evaluation of the inequality opposite vertex `v` gives its coefficient times a strictly positive number, so the coefficient is nonnegative.

At an internal node let `a` be the apex. Over all facet forms `r` with `r(a)>0`, choose a minimizer of `r(w)/r(a)` and call the minimum `t`. The checker verifies that this finite set is nonempty. All these ratios are nonnegative. The remainder `z=w−ta` is nonnegative on every facet. This follows from minimality for the positive-apex facets. For a facet vanishing at `a`, its value at `z` equals its value at `w`. The equality on the node span for each nonnegative combination now proves that every global inequality is nonnegative at `z`.

The minimizing facet vanishes at `z`. The child rank and kernel tests place `z` in that child's span. Apply induction and adjoin the nonnegative coefficient `t` of the apex. This works even for the zero remainder. Since all vertices have the same positive mass, the coefficients of the resulting combination sum to one whenever the input and vertices have equal mass.

Expanding every branch and sorting its vertex labels yields exactly the 1,006 distinct archived simplices. This proof establishes coverage directly from the input inequalities, without assuming that the input lists all extreme points or that adjacent face subdivisions agree.

## Reproduction

Run `node verify-face-fan.mjs polytope.json triangulation.json certificate.json` with Node 18 or later. The two original input files are in `research/math-fleet/workers/w160/vega16/ten/` at commit `942c1d05be3faaf9f172a6da097b79fbf4cf216a`. Their Git object IDs are `147a8b576d5cbc480925b2a558ae83a712ed0213` and `6d0564e4551d907108e911253a353e72c5e126cd`, respectively. The face hierarchy reproduces the apex and face conventions of the original `clip.py`. The certificates for redundant inequalities, rank checks, and simplex-opposite tests independently justify each routing step.

The certificate has 885 distinct nodes, 347 terminal nodes, and 12,912 nonnegative row decompositions with 21,402 nonzero terms. The largest coefficient or denominator is 30. The 432,239-byte JSON has SHA-256 `6f0b93bc5435d73c996a414f2241449e5e383addfa4d9cee3cacd01ad695acb3`. Node ranks, row signs, all decompositions, and all output simplex labels are recomputed.

A second reader, `replay-face-fan.mjs`, reads the certificate as untrusted input. It checks all 1,102 child incidences and independently recomputes rank lower bounds over the verified prime 65,521. Parent span containment and the nonzero child-defining form inductively give the matching rank upper bounds. The reader reproduced all 1,006 branch outputs and the same certificate digest. The two program bodies were exercised on the exact Git inputs in V8.

`ClosedMesh.lean` gives the finite-mesh interior-to-boundary argument by perturbing barycentric coefficients from `aᵢ` to `taᵢ+1` and normalizing. `FaceFan.lean` states the homogeneous minimum-ratio step and its induction rule, which adjoins the apex to an actual nonnegative child combination. `MeshTransfer.lean` binds an integer finite donor-mesh certificate to the existing `W160TenCover.Good` predicate through `W160TenSigned.signed_cover` and `transfer_at`. Its `good_of_positive` theorem permits a different graph automorphism at each donor. `Mesh289.lean` includes the concrete facet values of the three residuals at the 1,003-cell checkpoint and their signs on the transformed simplex 289. These are separate Lean source candidates awaiting native elaboration. The numerical fan certificate and the paper induction above cover the full mesh. Instantiating its 885 nodes in Lean remains a separate task.
