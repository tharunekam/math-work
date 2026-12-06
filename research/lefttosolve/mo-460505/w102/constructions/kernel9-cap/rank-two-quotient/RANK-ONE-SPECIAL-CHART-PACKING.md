# The residual rank-one host forces a large chart and further fiber packing

Conditional on the regular ternary translation geometry (2187,3,27), with the residual elementary-nine action (beta,gamma)=(0,0). Inputs: RANK-ONE-PROJECTION-PACKING.md, CHART-PROFILE-AND-GAMMA-ONE-OBSTRUCTION.md, INVARIANT-PENCIL-INVERSION.md, INVARIANT-FIBER-PACKING.md, and CELL-CHARACTER-BOUND.md (dc18dfeb149993380721c163afc983b8ce52400b). This does not solve the unrestricted root or change any constructive reservations.

## The remaining free rank-one orbit

Assume A=3 and B=2. There is exactly one free rank-one host orbit R; write F for its chart. I claim F must be one of the two large charts (which each have four selected short orbits), regardless of W_J.

If a representative U meets H, it meets H at a short outside J by the rank-one packing theorem. Its other three short directions are exterior, all in F. No two can belong to the same K-orbit: if x and g_w x both lie in U, for w nonzero, U and g_w U share g_w x and the fixed short in H, which forces U=g_w U, contradicting freeness. Therefore at least three selected orbits occur in F. At a fixed exterior u, exactly three translated hosts of R have points in the fiber. Each contributes a line parallel to the fixed short outside J, and therefore exactly one point per r value (that short has nonzero r). These three lines have disjoint exterior points: any intersection would be a second common projective direction in addition to the fixed short. Thus the contribution of R to each cell (F,d) comprises three distinct points at each u, with s_d short and 3-s_d nonshort. Here s_d is the number of the three exterior short orbits whose r coordinate is d, and sum s_d=3.

If U is disjoint from H, the projection U intersect E to the u-space is an isomorphism. In chart F represented by t, the nine exterior directions of U, each normalized to that t, are the graph
    (h0+L(u), d0+ell(u), u,t), u in F9,
where L:F9->F9 and ell:F9->F3 are F3-linear. Since the three stabilized orbits already use keys with r=0 over three different projective u directions, ell must be nonzero (and its one-dimensional kernel is the remaining direction), by the rank-one projection packing theorem. Its exterior K-orbit labels are
    (h0+L(u)+u^2/t,d0+ell(u)).
For two distinct inputs u,v with the same r label, z=v-u is a nonzero element of ker ell. Equal h-labels are equivalent to L(z)+(2uz+z^2)/t=0. For each of the two possible z this equation has exactly one solution u, because multiplication by 2z/t is invertible. Reversing the ordered pair replaces z by -z and gives the unique solution for that sign. Thus precisely one unordered pair has equal labels; the remaining seven labels are distinct and different from the repeated label. Both directions in this pair must be short, since otherwise the free orbit would cover the corresponding nonshort direction twice. The third point on their affine line in U is nonshort by the cap condition. U has four shorts, all exterior; the remaining two are singles in the other two r cells. In particular there are exactly three selected short orbits represented in U, forcing F large. In the repeated cell d*, the contribution of R consists at each u of one short point counted twice and one nonshort point. The other two cells each contain three distinct covered points, with s_d short and 3-s_d nonshort. Here s_d counts distinct short labels, s_d*=1 and sum s_d=3. The repeated short has degree at least two and hence weight at least one by integrality of w=(degree-1)/3.

These arguments do not assume that all selected short orbits occur in R; the large chart has four selected orbits, while R uses exactly three.

## Stronger cell relaxation when W_J=15

Retain the exact enumeration of 27,216 labeled weight inputs and 15 permitted colorings per weight-feasible input from INVARIANT-FIBER-PACKING.md. Its previous strengthened cell test left 5,616 colored tuples, of which only 1,692 have F large. In particular all cases with zero q-colored free J-host orbits disappear (their only previously feasible F were small charts).

We can also impose the following new packing test on the large special chart. Let c_d be the number of selected short orbits in its cell d, with sum c_d=4, and keep the old interval bounds. Let l=a+b be the number of fixed-J-direction host lines in that cell, m the number of active lines, and J_d the number of distinct shorts on those lines. In a mixed cell two active lines intersect in their unique short; J_d=1 and there are four distinct nonshort points. Otherwise J_d=m and the number of distinct nonshort points is 3l-m. These counts hold at every fixed u. The separate free rank-one orbit R contains 3-s_d nonshort points in this fiber cell except in the disjoint-H repeated cell, where it contains one. Distinct host orbits cannot share nonshort points. Therefore
    c_d >= max(J_d,s_d),
    c_d + J_nonshort(d) + R_nonshort(d) <= 9.
If the cell weight f_d is zero, every selected short has degree exactly one; therefore J_d+s_d<=c_d, and the repeated cell cannot have f_d=0. In the through-H case enumerate triples s_d in {0,1,2} summing to three. In the disjoint-H case enumerate the same triples with s_d*=1 for one chosen repeated cell d*, requiring f_d*>0. All tests are necessary, not sufficient. They allow every possible distribution in both cases. The bound of two per cell is already proved by the character lemma.

Independent Python enumeration (using interval sums) and JavaScript enumeration (using explicit c_d triples) agree:
    raw 27216
    weights 7380
    packing 11592
    old 5616
    large 1692
    new 1080
The six surviving labeled groups by (F,number of q-colored free J-host orbits) are (0,1):216, (0,2):144, (0,3):180, (1,1):216, (1,2):144, (1,3):180. Both rank-one types pass the new relaxation for exactly the same 1080 colored tuples. Thus an additional 4536 of the previous 5616 are excluded, and none of the remaining 1080 is certified as an actual cap or host partition.

## Reproduction

Independent exact scripts executed with Python 3.13.5 and Node v22.16.0, both exit zero. JavaScript stdout:
    {"stats":{"raw":27216,"weights":7380,"packing":11592,"old":5616,"large":1692,"new":1080},"hist":{"0,1":216,"0,2":144,"0,3":180,"1,3":180,"1,1":216,"1,2":144},"types":{"3":1080}}
The independent Python interval script has SHA256 9dbe54683b539df3b88ac2108b1e95ae3403b46dcb5bd97957fc3b414123d354. The JavaScript explicit-count script has SHA256 a31dc3b75125fc0cd4113b8c182721b91a759f7d0b1b6e7d7a838f82e4cbff36 and Git blob 4eed7cc84b17cde82b3cee5c1393c33737f7f070. An independent field enumeration tested all 648 normalized linear graph maps per chart, with ell nonzero, finding precisely one repeated pair in each. The proof above is independent of this enumeration.

No Lean kernel result, unrestricted existence conclusion, or upstream publication is asserted.
