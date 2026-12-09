# No weight-37 solid in the regular ternary translation model

**Theorem.** In the regular elementary-abelian ternary translation model with (v,k,m)=(2187,3,27), every four-dimensional vector subspace U has weight W(U)<=36. This excludes the final W(U)=37 case. It is a conditional obstruction, not a solution or disproof of the unrestricted registered MO 460505 existence statement.

Inputs are WEIGHT-37-EXCEPTIONAL-PROJECTION.md and WEIGHT-37-TWO-LINE-WEIGHT-6.md (proof commit 5aa602c0af780db3b43337486b5968b65f737b56, replay source commit 0b9a94fa57f48f9f81fc895e650a09b8f5cff03c), and the earlier W<=37 and tangent-score results cited there. In particular the only remaining W=37 type has ten short points forming an elliptic quadric, fourteen crossing hosts meeting U in secants, and two exceptional hosts meeting U in opposite-sign nonshort points. The exceptional hosts have equal two-dimensional quotient projections, so among the thirteen exterior affine slices nine have no exceptional lines and four have exactly two. Every slice has exterior weight M<=6, and every pair of positive exterior weights has sum at most four.

## A global bound on the crossing secant graph

Make a simple graph on the ten short points of U, with one edge for each of the fourteen crossing secants. Edges are distinct because two different hosts cannot share a two-dimensional vector subspace. The two nonshort points on each secant are used by that crossing host alone. The fourteen secants use 28 distinct nonshort points; the remaining two nonshort points are the directions of the two exceptional hosts.

Fix a short point s and its tangent plane. This plane contains exactly one short and twelve nonshort projective points. Thus exactly eighteen of the thirty nonshort points are outside it. Each selected secant incident with s has both its nonshort points outside the tangent plane. Each other selected secant has exactly one nonshort point outside the plane: it meets the tangent plane once, at a nonshort point, since the only short in the tangent plane is s. Writing d_s for the degree of s in the selected secant graph and e_s for the number (0,1,2) of exceptional nonshort points outside the tangent plane, exact counting gives

    18 = 2*d_s+(14-d_s)+e_s,
    d_s = 4-e_s <= 4.

This degree bound applies simultaneously to the crossing secants in all thirteen exterior slices.

## Few positive exterior points imply at most four crossing planes

In a slice, write h for the number of affine crossing planes; their directions are the two-dimensional vector secants in U. Each uses a distinct edge of the graph above. Two selected direction secants cannot meet in a nonshort point, by unique nonshort ownership. Therefore direction subspaces of edges with disjoint endpoints have zero vector intersection and span U, so their affine planes intersect in exactly one physical point. That point must have positive exterior weight: each nonshort and each weight-zero short is contained in exactly one host. Conversely, two edges sharing an endpoint have direction subspaces intersecting in a one-dimensional subspace. If their affine planes intersect, they share an affine line, which is impossible because distinct hosts have vector intersection dimension at most one. These statements also apply in the slices containing exceptional lines.

Claim: if M=0 or M=1 then h<=4.

If M=0, the affine planes must be pairwise disjoint. Their graph edges must thus pairwise share an endpoint. A simple graph of pairwise intersecting edges is a star or a triangle (if not a star, three edges form a triangle and no fourth distinct edge meets all three). Its number of edges is at most four by the global maximum-degree bound.

If M=1, there is precisely one positive point p, of weight one, which belongs to exactly 1+3*1=4 hosts in total. Write k for the number of crossing affine planes through p. Their graph edges are pairwise disjoint. Any other crossing plane has an edge sharing an endpoint with every one of these k edges, since it cannot meet any of their affine planes at a positive point. The other planes also have pairwise intersecting edges.

* For k>=3, no edge can meet all k disjoint edges. Hence all crossing planes contain p, and h=k<=4.
* For k=2, the remaining edges must connect the two disjoint endpoint pairs. They form a pairwise intersecting family in a K_(2,2) graph, so there are at most two. Hence h<=4.
* For k=0 or k=1, all graph edges pairwise intersect, so h<=4 by the star-or-triangle argument.

The claim follows, without any assumption about the positions of the exceptional lines.

## Final thirteen-slice contradiction

Use the earlier clean-slice bound h<=9-3*M+T and the two-line bound h<=11-3*M+T'<=11-3*M+T, where T is the sum over the ten tangent forms of the minimum of the three exterior bin weights. For M=0,...,6, the earlier weighted-cap census (positive weight <=3, pair sums <=4, and all pair differences nonshort) gives the upper bounds

    M       0  1  2  3  4  5  6
    T       0  0  0  2  4  6  9.

Together with the just-proved h<=4 when M=0 or 1, this yields

    M       0  1  2  3  4  5  6
    clean   4  4  3  2  1  0  0
    two     4  4  5  4  3  2  2

as upper bounds on h. These are upper bounds, not claimed realizable local covers.

Set delta=6-M for each slice. A clean slice contributes at most delta minus one if delta>0, and zero if delta=0. A two-line slice contributes at most 2+delta minus one if delta>0, and two if delta=0. The total exterior weight is 108-37=71, so the sum of the thirteen nonnegative deficits is 13*6-71=7. Every individual deficit is at most six; therefore at least two slices have a positive deficit. Summing the thirteen bounds gives

    sum h <= 4*2+7-2 = 13.

But each of the fourteen selected crossing hosts projects to exactly one quotient direction and occurs as a crossing affine plane in exactly one exterior slice. Thus sum h=14, a contradiction.

The arithmetic was independently checked by exact integer dynamic programming on the two displayed seven-entry upper-bound rows, with nine clean and four two-line factors: the maximum h at total M=71 is 13. This independently verifies the final inequality but is not needed for its proof.

Consequently no weight-37 solid exists. Combining this exclusion with the previously published universal W<=37 gives W<=36 in this regular ternary model. The theorem changes no constructive reservation, and asserts neither a new Lean-kernel acceptance nor a solution of the registered root.
