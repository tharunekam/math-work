# Sharp ten-point ordinary-minus-twice-holes bound

Every ten-point admissible template satisfies E-2H at most 66. Equality is attained at E66/H0. The resulting unconditional bounds at orders eleven through eighteen are 90, 120, 156, 198, 247, 304, 369 and 442. In particular an eleven-point template with at most two holes has at most 94 ordinary triples, and a twelve-point template with at most two holes has at most 124.

An admissible template has a tetrahedron-free ordinary 3-graph and directed pair arcs with no opposite pair. Ordinary triples contain no directed fork. A hole is a triple which is neither ordinary nor a directed fork.

## Previous finite prerequisites

The nine-point E-2H bound 48 is in tree 2809793befe430531ad4b72ccc1a539b9d069ba1. The earlier ten-point packet c66aba0418ede2c1f4ef6f4fb96fcf480fcab80d excludes E68/H0 and E70/H1 and gives minimum holes 4, 4 and 6 for ordinary counts 73, 74 and 75. The ten-point absolute ordinary cap is 75.

The independent E71/H2 exclusion, giving E at most 70 for H at most two, is in the W67 low-endpoints tree e0f33a4faf2281b58c49aee56db58d2a71861c60. Its proof is blob 087f19e4f2bec18f1e1c49067f4d9e7a358de90f and its primary receipt is b1143f35ba83a2a492d709c1a4cc9a2a4a301663.

The previously excluded E67/H0 extensions of an E48/H0 nine-point parent are in tree 417a14677e779c1d62deef60b2b6079b085060dd at commit 1754665e5d86d0113f9b04d9a46645092efa8602. The same packet directly checks an E66/H0 positive witness.

## The remaining zero-hole frontier

Every nine-point deletion of an E67/H0 template has at most 48 ordinary triples. The previous E48-rooted exclusion improves that maximum to 47. Each ten-point ordinary degree is therefore at least 20. Their sum is 201, so nine degrees are 20 and one is 21. Removing a degree-20 vertex gives an E47/H0 parent.

An E47/H0 nine-point template has maximum eight-point deletion at least 32 by deletion averaging. The complete eight-point hole-free cap is 34. The necessary eight-point ordinary census therefore consists of 1017 E32, 195 E33 and four E34 types, for 1216 types in total.

The direct marked two-step search visits all 2585 hole-free orientations of these types. The first attachment has 1407405 fork-compatible choices, 13298 tetrahedron-free directed E47 lifts, and 7159 whose new vertex has minimum degree. Exactly 83 second attachments have the required E67 degree sequence. All contain an ordinary tetrahedron.

An independent reconstruction with the earlier pinned ordinary-isomorphism code gives 3462 distinct labeled first links, 2505 within-parent ordinary types and 1241 global ordinary E47/H0 types. They have 2669 hole-free row assignments. The independent terminal search tests all 52533927 incoming/outgoing choices for these assignments. Among 4069818 choices with the required fork count, 31 have the required degree sequence. Direct reconstruction from all ten rows finds an ordinary tetrahedron in all 31. The difference between 83 and 31 comes from isomorphic first-stage constructions appearing repeatedly in the direct marked search.

Thus E67/H0 is impossible.

## The one-hole frontier

For an E69/H1 template on ten points, each nine-point deletion avoiding the hole vertices has at most 50 ordinary triples, and deleting a hole vertex leaves at most 48 ordinary triples. If no E50/H1 parent and no E48/H0 parent occurs, the seven deletions at vertices outside the hole have at most 49 edges and the three deletions at hole vertices have at most 47. Their cap sum is 7*49+3*47=484, while their actual sum is 7*69=483. At least two hole-vertex deletions must then have exactly 47 ordinary triples.

Every candidate is consequently an extension of an E47/H0, E48/H0 or E50/H1 nine-point parent. The complete roster sizes are 1241, 57 and 75. Their exact qualifying orientation counts are 2669, 110 and 103.

A new vertex with incoming set I and outgoing set O introduces choose(|O|,2) forks at its own centre and the sum of the old outdegrees at I further forks. The sets are disjoint. All other new triples must be ordinary, apart from exactly one new hole for a hole-free parent or zero new holes for a one-hole parent.

For the E47, E48 and E50 strata respectively, the primary search tests 5144886, 165330 and 124012 incoming/outgoing assignments with the correct fork count. They yield zero tetrahedron-free E69/H1 children.

The independent obstruction check lists all old ordinary triples which would complete a tetrahedron together with the new vertex if no extra hole were removed. In the zero-new-hole case any such triple is fatal. In the one-new-hole case one omitted new pair can destroy every bad tetrahedron exactly when all the bad old triples contain that same pair. Intersecting their old vertex sets tests this condition directly.

## Signed bound and deletion transfer

For H equal to zero, one, two, three or four the ordinary caps are now 66, 68, 70, 72 and 74. For H at least five the absolute ordinary cap 75 gives E-2H at most 65. This proves the claimed bound. The retained E66/H0 witness proves sharpness.

Both ordinary triples and holes restrict hereditarily to induced subsets. Each triple occurs in exactly n-3 single-vertex deletions. If an order n-1 bound on E-2H is B, the order n bound is therefore floor(n*B/(n-3)). Iterating from order ten gives the stated higher-order bounds.

## Reproduction and status

Run node verify.js to replay the main searches and the independent terminal checks. Run node rebuild.js to regenerate the full parent rosters from four vertices. Full parent words, all required sources and per-parent results are retained. The optional pinned exact-old-hole replay is separately identified in its receipt.

The new computations ran in the JavaScript V8 code-mode runtime while the native executor was offline. A native Node shell replay and the complete Lean formalization of the finite census remain pending.
