# Fixed point–invariant line incidence identity excludes q=2

Scope: the regular ternary translation model of MO 460505 with (v,k,m)=(2187,3,27) and linear automorphism g=I+N of Jordan type (3,3,1). This is a conditional result, not the unrestricted existence statement.

Inputs: CHART-NORMAL-FORM.md (9d513090822d3f69862f635f5fda0564c9c4cf1d1 contains its verifier), and AFFINE-COMPANION-PLANE-ORBITS.md (f0cfdf79405e4a215da02131ef26a327478b793e), especially sections 1–4. Use the latter's notation H=ker N, E=ker N^2, F=im N^2, Q the four short directions in H, q=|Q intersect PG(F)|, j=3r the number of invariant vector hosts besides H, U the invariant outside-F stabilized nonvector translation orbits, and A_i,B_i the other invariant nonvector orbit counts (B_i for nine E-points).

**Theorem.** Necessarily r+B_0=3q. In particular q=2 is impossible, and for q=1 one has U=2, A_0=0, B_0=3-r. For q=0 this gives B_0=r=0, consistent with the earlier equations. No packing enumeration or unpublished companion bound is needed for the new conclusion.

## Proof

Fix the point 0 in H. Count the nontrivially g-invariant geometric lines L contained in E but not in H. In E, the g-action on each H-coset is translation by a constant vector of F. The eight moved cosets correspond bijectively to the eight nonzero step vectors in F. Precisely 2q of these have short step direction, and each such coset has nine disjoint 3-point orbit lines. A nonshort orbit triple is not a geometric line, and there are no other nontrivially invariant lines. Therefore there are exactly 18q lines L.

For every such L, the geometric hull of L and 0 is a plane: choose two different points of L and the point 0, which lies outside L since L is disjoint from H. That noncollinear triple generates the hull. Since g fixes 0 and preserves L setwise, this plane is g-invariant. The operation associates a unique plane to each L; a plane containing both L and 0 must equal their hull since all planes have size 27.

Conversely, count such lines in each invariant plane through 0. The fixed host H contains none. An invariant vector host K other than H has a cyclic length-three Jordan block, with one-dimensional fixed line short and two-dimensional intersection with E. The six nonfixed E-points in K are precisely two moved short orbit lines. There are j=3r such vector planes through 0 (any vector coset containing 0 equals its host).

An invariant nonvector plane through 0 meets H. Its fixed-point count is exactly three: its intersection with H has at most three points and its size is divisible by three by the order-three permutation on its 27 points. The fixed points form a geometric line. All other E-points must be in moved short orbit lines, since a moved nonshort orbit triple would generate its H-coset, contradicting that this is a nonvector plane. At most 2q<=4 moved H-cosets can supply such a line, each at most one. On the plane's 117 geometric lines the fixed line count is divisible by three, and exactly one is fixed pointwise. No moved long line is invariant (AFFINE-COMPANION-PLANE-ORBITS.md section 1). Thus there are exactly two moved invariant lines. Such a plane has nine E-points and belongs to a B_0 orbit, and conversely every g-fixed member of a B_0 orbit meets H in a line by section 3 of that input.

Each B_0 translation orbit contributes exactly 27 distinct g-fixed planes. Translation by H commutes with g and preserves this collection; it is transitive on the 27 fixed points of g in H. Counting pairs (fixed plane in this orbit, point of its intersection with H) gives 27*3 incidences, so exactly three such planes contain 0. This count does not require the translation stabilizer to be trivial.

Consequently the partition of the 18q lines by their unique plane with 0 has exactly 3r+3B_0 parts, each of size two. Equating the counts yields 18q=6r+6B_0, or r+B_0=3q.

The first exact exterior-orbit equation of the pinned input is 8=2r+3A_0+U+2B_0. Substituting gives

    8 = 6q + 3A_0 + U.

All quantities on the right are nonnegative integers. q=2 is impossible. q=1 forces 3A_0+U=2, so A_0=0,U=2 and B_0=3-r. The other two companion equations in that case give 3A_i+2B_i=6 for i=1,2, so each (A_i,B_i) is (2,0) or (0,3).

## Independent count by fixed-point pairs

The same identity follows without choosing a particular fixed point. There are 27*18q pairs (x,L) with x in H and L a moved invariant line. Each pair generates its unique invariant plane. The invariant vector planes other than H comprise nine invariant cosets per host, with three fixed points and two moved invariant lines per coset, giving 9*j*3*2 incidences. The B_0 orbits give 27*B_0*3*2 incidences. All other invariant planes contribute zero. Equating gives 486q=54*j+162*B_0, the same identity.

These are exact incidence proofs based on the pinned structural and exterior-orbit arguments; no Lean checker or unrestricted solution is claimed. The q=1 conclusion does not depend on the previous local U<=4 archive. The remaining q=0 and q=1 cases, and the asymmetric translation case, are open. No constructive interval or W124 scope was touched.
