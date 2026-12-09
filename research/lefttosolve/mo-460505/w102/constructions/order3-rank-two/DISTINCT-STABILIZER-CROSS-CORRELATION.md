# Distinct outside-F stabilizers exclude two invariant quotient classes

Scope: conditional regular ternary translation geometry (2187,3,27), residual Jordan type (3,3,1). This extends EIGHT-STABILIZED-QUOTIENT-CLASSES.md at b49c11000d22aa9ffa1432f6b9005287658dae6e and AFFINE-COMPANION-PLANE-ORBITS.md. Number the eight classes 0 through 7 in the order of that table. No reserved Bose interval or W124 scope is touched.

**Theorem.** If an invariant stabilized nonvector translation orbit with stabilizer s outside F has class 4 or 5 (orbit pairs (6,64) and (6,66)), no invariant stabilized nonvector translation orbit with a different stabilizer t outside F exists. If its class is 7 (orbit pair (60,61)), the other stabilizers, if any, all project to the single fixed projective direction (1,0) in the normalized R^2 model of V/s. In particular at most one other such stabilizer exists.

## Geometric reduction

Write H=ker(g-I), F=im(g-I)^2, E=ker(g-I)^2. Let P,Q be invariant representatives under g for two such orbits with distinct stabilizer lines s,t outside F. Each is the full inverse image of a nine-point Sidon set in V/s or V/t respectively, and is disjoint from E. Both P and Q project to nine distinct points A,B in W=V/(s+t), of dimension five. In fact both nine-point images project injectively even into V/H: otherwise two entire parallel stabilizer lines in one plane would lie in the same coset of the vector host H, giving at least six points of intersection between distinct geometric planes. Thus no two points of A, or of B, differ by a vector in H/(s+t).

For any translate of Q, every common point of its W-image with A corresponds to exactly one actual common point: inside the matching fiber of V->W, the respective points of P and the translate of Q form affine lines with independent directions s,t in the two-dimensional fiber, so meet in exactly one point. Since the geometric planes cannot coincide (their translation stabilizers are different), all the 243 cross-correlations |A intersect (B+w)| belong to {0,1,3}.

If a cross-correlation is three, the corresponding three actual intersection points form a geometric line. It cannot be short, because a short line in P must have direction s and a short line in Q must have direction t. The two-dimensional affine direction support of any long line has all four projective directions nonshort, by PROJECTIVE-TRIANGLE.md. It cannot intersect H nontrivially: a common nonshort direction would force its unique vector host to be H, which contains s and cannot be the host of a long line in P (STABILIZED-PROJECTION.md). Therefore its projection into V/H is a noncollinear ordinary affine triple. In ternary coordinates, the sum of its three distinct projected point vectors is nonzero.

Finally for any nonzero projective direction in W, at most three unordered B pairs can have that direction. Indeed there are precisely three projective directions above it in V/t, and all 36 pair directions of the nine-point Sidon set in V/t are distinct. This condition does not presume any choice of the missing coordinate or any particular shape of Q.

These four necessary conditions (correlation, injection mod H, noncollinearity of common triples mod H, and direction multiplicity at most three) involve only the projected points in W. They apply to all possible lifts and all compatible local line signs.

## Complete finite domain

Put R=F3[e]/e^3 and normalize P/s to one of the eight representatives in the pinned classification. Its coordinate transformations are invertible R-linear maps and fixed translations, preserving the action. Fixed translations on P do not affect any of the four conditions, which range over every relative shift. Under the linear change the image of t in V/s is some nonzero fixed projective direction of e^2 R^2. Enumerate the four possibilities (a,b)=(1,0),(0,1),(1,1),(1,2). Transform the two R-coordinates (x,y) into (b*x-a*y,c*x+d*y), where (c,d)=(1,0) if a!=0 and (0,1) otherwise. This is invertible and takes the chosen fixed direction to the last digit of the second coordinate. Delete that digit to obtain W, whose action is Jordan (3,2). Its image of H is the remaining bottom coordinate of the first chain. The image of E is specified by both leading coordinates zero.

W has 216 points outside the image of E. They partition into 72 orbits of size three under g. Since Q is invariant and disjoint from E, its image B is a union of exactly three distinct such orbits. Enumerate all binom(72,3)=59640 choices for each of the 32 (P class, t direction) combinations. This includes every possible B even without the constraints of lifting to a Sidon set. No normalization or symmetry of B is assumed.

For each choice compute the 243 differences multiplicities via all 81 ordered A-B pairs; each shift with multiplicity three yields the intersection triple in A. Check the four necessary conditions in the order above. The exhaustive results are given below, ordered by (a,b) as listed above; each tuple is the number after all four screens (zero is a rigorous exclusion).

| class | survivors in four t directions |
|---|---|
|0|162,162,234,54|
|1|414,486,459,459|
|2|414,486,459,459|
|3|648,324,324,18|
|4|0,0,0,0|
|5|0,0,0,0|
|6|324,324,324,54|
|7|162,0,0,0|

For each of classes 4 and 5 the earlier three stages have counts (87,492,24,66), (81,486,18,54), (27,81,0,0), respectively. All residual rows violate the three-lift bound. In class 7, three directions are already excluded at the injection screen. A surviving row is only a necessary projection and need not lift.

For class 7, all other stabilizer directions t lie in the same two-dimensional space above its sole permitted projective direction of V/s. The short cap contains s and cannot contain two additional projective points in that two-space. This proves the final assertion of the theorem.

## Consequences for the orbit equations

Use U and U_s from AFFINE-COMPANION-PLANE-ORBITS.md. Each of classes 4,5,7 has one equal-label pair, so its presence implies U_s<=3 by the established inequality 9 sum(1+e(P))+a_s<=36. Classes 4 and 5 force U=U_s<=3. Class 7 forces U<=3+4=7. Consequently for any arithmetic pattern with U>=4, classes 4 and 5 are impossible, and for U>=8 only the five distinct-label shapes (classes 0,1,2,3,6) can occur, independently of q. When U>=4 and class 7 occurs, only two distinct outside-F stabilizers are possible, and the second lies over the specified normalized direction. The remaining five shapes and lower-U patterns require further compatibility; this is not a proof of nonexistence of the entire symmetry type.

## Reproducibility

The two independently executed implementations agree on every one of the 128 stage counts, covering 1,908,480 physical projected orbit unions. The JavaScript version uses digit-by-digit arithmetic, explicit shift buckets and ordinary integer arrays. The Python version uses independently generated NumPy coordinate arrays, vectorized difference histograms and direct shift-index extraction. Both use exact integer arithmetic; no optimization solver or floating-point tolerance is involved.

- distinct-stabilizer-cross-screen.js: source commit 538666db127ff677b378dba5f57c34d448c342fe, read-back blob 9a271ef5e096ce0ddae5bd9bf6ecd26a2b258e19 identical to executed source.
- distinct-stabilizer-cross-replay.py: source commit 9041fc4206bea4fd5cf47e9f8d3c8175810e5613, Git blob 146a3a07ca98a51c259d6e850046f694db4ef1f6 identical to locally executed source. SHA-256 1340fd544a14e84e1dc95887d956a7c3034f9c7980c707e1b081d71692d30352. Command OPENBLAS_NUM_THREADS=1 python distinct-stabilizer-cross-replay.py exited zero; stdout SHA-256 54f3e1aa8c23e7a9e608b9cc50ade6cc1c55fe992804c5ddf56f3c5166826d0d.

The official root remains open. This is a finite conditional mathematical obstruction with independent exact replays, not a new Lean-kernel verdict or upstream submission. The guarded generation-18 renewal and constructive continuation were still queued at inspection; no competing renewal or overlapping search was started.
