# No two distinct-label triple packs at different outside-F stabilizers

Scope: regular ternary translation witness (2187,3,27), residual Jordan type (3,3,1), not the unrestricted MO 460505 existence theorem. The eight local quotient classes are numbered 0--7 as in EIGHT-STABILIZED-QUOTIENT-CLASSES.md at b49c11000d22aa9ffa1432f6b9005287658dae6e. Use the notation H,F,E,q,U,U_s of AFFINE-COMPANION-PLANE-ORBITS.md.

**Theorem.** Suppose P is a g-invariant stabilized nonvector plane with outside-F short stabilizer s, and that t is a different outside-F short stabilizer. Among invariant nonvector translation orbits with stabilizer t and three distinct leading point-orbit labels (e=0), at most three can exist. If three exist, P/s must have class 1 or 2; moreover, those three t-quotients cannot all have class 1 or 2. Consequently two different stabilizers cannot each support three distinct-label orbits. In particular U=8 is impossible for q=1 and q=2; for q=0, U=8 requires the multiplicity partition 3+2+2+1 or 2+2+2+2.

## Geometric packing conditions

The cross-correlation argument in DISTINCT-STABILIZER-CROSS-CORRELATION.md identifies the nine-point images A,B of P,Q in W=V/(s+t). They are injective even modulo H. For each of the 243 relative shifts the intersection size is 0,1,or3, and the last case has three points forming a long geometric line, whose image modulo H is an affinely noncollinear triple.

A projected block of a stabilized plane determines its unique vertical-translation orbit of geometric lines, by STABILIZED-PROJECTION.md. Fix a long line L contained in a t-stabilized plane: such a plane contains L+t as well. These lines are disjoint since the direction t cannot belong to the long line's host (a long line in a t-stabilized nonvector plane cannot have host containing t). Hence any two t-stabilized planes containing L have at least six common points and must be equal.

Now fix P. If two relative shifts of Q gave the same projected intersection block of A, their geometric intersection lines in P would be translates by s of one another. After translating one Q by that s-offset the two t-stabilized planes contain the same line and hence coincide. The projected shifts then agree, because s and t vanish in W; the stabilizer of Q is exactly t. More explicitly, projected shift difference zero follows from equality of the translates modulo the stabilizer t after correcting by s. The same proof with roles exchanged forbids repeating a B-block. This argument also shows that two *different translation orbits* with stabilizer t cannot use the same block of A in any of their cross-correlations with P. Otherwise the corrected translates would coincide, contrary to their being different translation orbits.

For any candidate Q/t write D for its 36 unordered projective pair directions, and C for the set of A-blocks forced by its size-three cross-correlations. For distinct t-stabilized translation orbits their D-sets are pairwise disjoint (matching a direction permits two entire t-lines to be aligned by translation), and their C-sets are pairwise disjoint by the preceding paragraph. These are necessary conditions irrespective of additional host or cap constraints.

## Finite domain and class restriction

Normalize P/s to one of the eight known local representatives. Use R=F3[e]/e^3 and the encoding x+27y with ring digits u+3j+9h. As in the earlier cross-correlation theorem, the image of t in V/s can have any of four projective directions in e^2 R^2, represented by (a,b) in {(1,0),(0,1),(1,1),(1,2)}. The transformation (x,y)->(b*x-a*y,x) for a nonzero, or (x,y)->(b*x-a*y,y) for a zero, makes this direction the last digit of the second chain. Deleting that digit gives W with Jordan type (3,2).

The 216 exterior points in W form 72 three-cycles. B is the union of three of these cycles, giving binom(72,3)=59640 choices per class and t-direction. For each cross-compatible B, lift its three cycles to the six-dimensional quotient V/t. One can choose a Jordan basis in V/t lifting the two chains of W: the missing fixed coordinate is the image of s. The shortened chain necessarily extends to length three, because V/t has Jordan type (3,3); choose its cyclic generator lifting that of W and take its successive N-images. The first full chain lifts as a full chain as well, giving the desired coordinates. Every lift is determined by three independent initial missing digits in F3. Translating by the missing fixed coordinate allows the first digit to be fixed to zero without changing D or C or any necessary condition; this leaves nine normalized choices, or 27 physical choices without normalization.

Reject a lift unless it is Sidon, has affine rank at least five and has three distinct leading labels. The latter condition is exactly e=0. The rank-six lifts with an opposite pair of leading labels are precisely classes 1 and 2: this follows from inspection of all eight representatives; rank and the opposite-pair condition are invariant under the R-linear transformations and fixed translations of the classification. The other rank-six class 0 has three distinct projective leading directions; classes 3 and 6 have rank five. Classes 4,5,7 have e=1.

For each admissible lift compute its D-mask and C-mask. Deduplicate identical mask pairs: two identical D-masks are nonempty and cannot occur together in a disjoint packing, so deduplication preserves existence. The first verifier uses the 120 nonfixed g-orbit direction mask (D is invariant), initial digit zero, span closure, cached shift histograms, and recursive filtering. The independent replay uses all 27 lifts, masks on actual projective direction labels, Gaussian elimination, direct difference histograms, and a clique search on adjacency bitsets. The independent counts of physical lifts divided by three agree with every normalized count, as do the mask pair counts and all packing decisions.

Both computations cover all 1,908,480 projected choices. For each class, the four t-directions are in the order above. The table gives distinct (D,C) mask pairs with e=0, followed by those further restricted to rank six with an opposite leading pair.

| A class | all distinct-label masks | rank-six opposite-pair masks | triple possible (all) |
|---|---|---|---|
|0|324,324,450,54|324,324,432,0|0,0,0,0|
|1|504,405,999,999|324,0,270,270|0,0,1,1|
|2|504,405,999,999|324,0,270,270|0,0,1,1|
|3|1242,486,486,0|594,486,486,0|0,0,0,0|
|4|0,0,0,0|0,0,0,0|0,0,0,0|
|5|0,0,0,0|0,0,0,0|0,0,0,0|
|6|486,486,486,36|486,486,486,0|0,0,0,0|
|7|378,0,0,0|0,0,0,0|0,0,0,0|

There is no packing of four in the all-distinct-label columns, and no packing of three in any of the restricted columns. This proves the first assertions. If two different stabilizers each support three distinct-label orbits, apply the triple condition to every plane in each of the two groups, using the other group as the triple. Every quotient in both groups must have class 1 or 2, contradicting the restricted triple exclusion.

## Orbit-equation consequence

At U=8 the earlier cross-correlation theorem excludes classes 4 and 5 (which force U<=3) and class 7 (which forces U<=7), so all the U orbits are distinct-label. Each stabilizer supports at most four by the E-direction budget. At least two stabilizers are needed, and the four-packing exclusion therefore bounds each multiplicity by three. There are precisely 4-q outside-F short directions in H. For q=2 the total is at most six; for q=1 the only partition of eight into at most three parts each at most three is 3+3+2, now excluded. For q=0, at most four parts are allowed, and at most one may equal three. The only remaining partitions of eight are 3+2+2+1 and 2+2+2+2. These are necessary patterns only, not constructions.

## Executed verification and limits

- class-one-two-triple-packing.js, source commit 4877ffc1e4619111e210f43131826bd748ae429a, Git blob 727443f2130073e4be21f84a8eb056e8bf5a4e20.
- class-one-two-triple-packing-replay.js, source commit ad7d378d8ce9afca7cb4b8c5b0d8840e43c4651f, Git blob f19a1943fe0ca5326d5aa849aa336fbec09eb0b8.

Both standard-JavaScript functions executed successfully in the tool runtime, returned all 32 rows, and were read back exactly after publication. Each can be replayed with Node.js, which prints the 32 rows; no package or optimization solver is required. No local Lean executable was available; this is an exact conditional mathematical obstruction with independent executable checks, not an official Lean checker result. No reserved Bose interval or independent W124 scope was touched. The original existence statement is not solved.
