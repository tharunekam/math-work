# Exact balanced-fiber restriction for the remaining order-three Jordan type (3,2,2)

Conditional on the regular elementary-abelian translation model (2187,3,27), not the registered unrestricted existence theorem. This starts a new symmetry lane after the order-nine exclusions in ../kernel9-cap/NO-NONPOINTWISE-ELEMENTARY-NINE.md and ../kernel9-cap/rank-two-quotient/NO-GAMMA-ZERO-HOST-COVER.md. Inputs: ../LINEAR-FIXED-PLANE-BOUND.md, ../EXTENSION-112.md, ../PROJECTIVE-TRIANGLE.md, ../WEIGHTED-CAP-SECTIONS.md. No reserved Bose interval or W124 assignment is changed.

## Coordinates and exact cap conditions

Suppose a linear automorphism g=I+N has Jordan type (3,2,2). Write coordinates (h,j,v,t), with h=(h1,h2,h3) in F3^3, j,t in F3, and v=(v1,v2) in F3^2. Its action is

    g(h,j,v,t)=(h+(j,v1,v2),j+t,v,t).

The fixed space H={j=v=t=0} is a vector host and has four short projective directions Q, a quadrangle. Let a=(1,0,0) in H. The hyperplane E=ker(N^2)={t=0} has no shorts outside H: for any x in E outside H, its three distinct projective images x,gx,g²x are collinear, contrary to invariance of the cap. Every other short can therefore be normalized uniquely to t=1. Its g-orbit has a unique representative with j=0. The 108 exterior shorts comprise 36 three-element orbits, represented by nine cell subsets C_v of H. Each label c in C_v contributes the orbit

    (c+(binom(j,2),j*v1,j*v2),j,v,1),  j in F3.

The following exact constraints follow by taking three normalized affine representatives summing to zero. Their t-sum is zero automatically. The v values are either all equal or the three distinct points of one affine line. The j values are either all equal or all distinct.

* Within C_v, a pair of distinct labels cannot differ in a direction of Q (choose the same j and the short at infinity), or in direction [a] (two points from one orbit and one from the other, with distinct j). A triple of distinct labels cannot sum to 0 or -a: all equal j give zero contribution in h, whereas distinct j contribute a. These are the entire same-cell conditions. If labels repeat, the pair restrictions already cover the potential triple; a single orbit is not collinear.
* For any affine cell line v0,v0+d,v0-d with d!=0, any labels c0,c1,c2 from the respective cells must satisfy
      c0+c1+c2 not in {0,-a+(0,d),-a-(0,d)}.
  Indeed equal j contribute zero, and distinct j contribute a and one of the two signed differences d in the last two h coordinates. Every displayed forbidden sum is attained by such a j assignment. No pair of cells alone gives a collinear triple because the v coordinates could not sum to zero.

A short at infinity and two affine points require identical j,v, so only the Q pair restrictions are needed for such triples. Thus these conditions exhaust the cap condition. Independent translations of the label sets preserve each local cell condition, since triple sums are unchanged by a common translation in characteristic three.

## Exact cell and line census

There are 234 projective quadrangles Q in PG(2,3). For each, enumerate all locally admissible subsets containing 0 and keep the least mask among their translates containing 0. The complete local census, grouped by Q, is:

| Number of Q | a in Q | two-label classes | three-label classes | four-label classes | five-label classes |
|---:|:---:|---:|---:|---:|---:|
|72|yes|9|31|35|3|
|54|no|8|18|12|1|
|108|no|8|21|16|0|

There is no locally admissible six-set. For each Q and each of the four projective cell-line directions d, compute the maximum sum of three cell cardinalities under the cross-line condition above. The first two sets may be taken at translation representatives: if they are translated by b1,b2, translate the third by b1+b2 to absorb their effect on the sumset. Enumerate all three sizes in increasing order, all first two normalized classes, and all translates of each class for the third. To test a total of at least 12, all three sets must have at least two labels since each has at most five. The ordering of sizes is legitimate because the cross-line forbidden sum is symmetric in the three cells and depends only on the direction up to sign. For every one of the 936 cases the exact maximum is 12. Both the strict upper bound and a feasible twelve-label line were verified by the independent physical-orbit implementation.

**Theorem. Every cell contains exactly four short orbits.** The nine cell sizes sum to 36. In any parallel class, the three disjoint lines each have at most 12 labels in total; hence all three have exactly 12. Thus every one of the twelve affine lines has size sum 12. For a given cell v the sum over its four incident lines is 48, but also equals 36+3|C_v|, since every other cell occurs on just one of these lines. Hence |C_v|=4. In particular each of the nine affine four-dimensional fibers with v fixed contains exactly twelve shorts.

A further necessary condition on the translation classes of the four-sets is obtained by taking every unordered triple of classes (allowing repeats) for each cell-line direction, retaining it if some translations satisfy the cross-line condition. Each class used by a full nine-cell cap must appear in a retained triple in every direction. Repeatedly delete classes without this support, restricting each triple to the current common domain. The exact resulting counts are:

| Number of Q | Initial four-set classes | Sorted triple counts in the four directions | Remaining classes |
|---:|---:|---|---:|
|72|35|286,286,286,299|31|
|54|12|60,60,60,60|8|
|108|16|122,122,123,129|14|

The direction-local support deletion is sound by induction: a realized assignment uses only classes that have partners on each line through its cell, and those partners are never deleted. It does not impose simultaneous translation offsets between lines. In particular it does not exclude all 234 quadrangles.

## Host consequences

E has exactly four shorts and contains only H as a vector host. Any other contained host would have all its four shorts in H and would share at least two independent directions with H, impossible. Therefore the general hyperplane incidence identity gives W(E)=24+3=27, and W(H)=27. Each of the other 108 hosts intersects E in a projective line and meets H in at most one short. The sum of d(s)-1 over the four H shorts is 3W(H)=81. Consequently exactly 81 of the 108 other hosts meet H in a short, and exactly 27 are disjoint from H.

For every affine cell line in the v-plane, the equation ell(v)=b*t defines a six-dimensional vector hyperplane containing H. It contains exactly 36 exterior shorts and four in H, hence n=40. The general hyperplane inequality n+7a_H<=146 gives at most 15 contained vector hosts (here a_H denotes the host count, not the vector a). These twelve explicit 40-short sections are new constraints on the residual symmetry.

## Verification and limits

Independent Python enumeration used field sum formulas and translation-normalized masks; the JS replay derives forbidden same-cell masks from actual 81 normalized physical points, and independently obtains cross-line forbidden sums by enumerating nine pairs of j values and constructing the third point. Both agree on all counts, including the 936 line maxima and the common-domain deletions. The JS source was executed in the connector JavaScript runtime, with assertions passed, then published at 7a5903c065f8135d703b5855c502c351a4c3f934, Git blob a3602d93102ea4505c00fa2b55f6a698ab700345, and read back byte-for-byte equal. Run node verify-balanced-fibers.mjs. It uses no external dependencies, random search or numerical tolerance. The independent Python replay exited zero. The precise shape domains and translation consistency across the affine plane, the host partition, and the other Jordan type (3,3,1) remain open. No Lean verdict, root proof, upstream submission or merge is asserted.
