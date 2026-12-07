# The four-maximum histogram at square sum 284

Assume a regular completion with weight-twelve pivot z and nonpivot histogram (nine marks of weight one, one of weight two, twenty-three of weight three and four of weight four). Of the 109 vector planes, 37 contain z and the remaining 72 carry four positive marks each. The positive nonpivot set has 37 elements. A mark of weight w belongs to 3w nonpivot planes. Through a weight-four mark the other 36 marks occur exactly once among these twelve planes. A weight-zero ray has total plane degree one. In particular an intersection at a nonshort ray identifies the two planes.

## Six planes through two maxima

There must be six distinct planes containing two maxima apiece. A plane containing four maxima would consume all six pairs, leaving each light mark to meet four maxima in three planes. A plane containing three maxima would leave just three possible double-maximum planes, one through each of its maxima paired with the fourth. A light appearing in the triple plane can save two of the four required separate incidences and at most one such light fits. The three remaining double planes can save at most six more across all lights. Nine savings are needed. Thus each pair of maxima has its own plane. A nonmaximum lying in two of the six planes must lie in the two corresponding to complementary maximum pairs. Such a pair of planes can share at most one mark.

Enumerating the occupancy of each complementary pair and the number of its unshared lights gives 150 patterns before relabelling the four maxima and 16 afterwards. The script layouts-284.py enumerates each one, including the possibility that a shared occupant has weight two or three.

## Signed representations

In each of the six planes, four cap rays form a quadrangle. Their ternary vectors satisfy a relation with all four coefficients nonzero. Signs may be normalized to one along a spanning forest of the point–plane incidence graph by choosing point signs and scaling equations. The remaining signs take both values. Let V be the universal quotient of the free labelled vector space by these six relations. If the negative mark a does not already occur in these six quadrangles, adjoin it as a free generator.

In characteristic three the signed tensor identity for the projective columns has one positive contribution per high or light, one negative contribution from a, and zero from every weight-three mark and the pivot. This follows from the hyperplane weight identity, equivalently by evaluating the tensor on each linear functional and using polarization. On the row space of a physical map out of V the induced symmetric form therefore vanishes identically. Extend that row space to a maximal totally isotropic space. It contains the full radical and has Witt index on the nondegenerate quotient. Any cap or known-secants conflict found there persists after further quotients, since a quotient cannot separate coincident rays or coincident forced nonshort incidences. If a whole line or one of the necessary points collapses in that further quotient it already violates the cap or distinctness.

Two complementary host planes with no common mark are disjoint, since each nonshort in a host is covered by it alone. They require ambient vector rank at least six. If all three complementary pairs share a mark, any two such planes already require rank five. After diagonalization and these bounds just 56 signed systems remain. The independent total numbers of maximal isotropic subspaces for the occurring nondegenerate polar spaces of ranks 3, 5, 7, 9 and split 10 are respectively 4, 40, 1,120, 91,840 and 183,680. The reduced row echelon enumeration checks precisely those counts in the transcript.

Of 2,950,764 maximal images, 1,751,118 collapse a marked ray or pair, 1,158,846 have a collinear triple, 29,728 identify nonshorts of different double-maximum planes, and 10,432 conflict with a further forced maximum-to-mark secant. Exactly 640 remain. Normalizing the first independent basis and its independent signs gives 320 labelled configurations. All have signed rank six. All have the same arrangement, with the highs numbered 0 to 3 and lights numbered 4 to 12.

| Maximum pair | Remaining two marks |
| --- | --- |
| 0, 1 | 4, 13 |
| 0, 2 | 5, 14 |
| 0, 3 | 6, 7 |
| 1, 2 | 8, 15 |
| 1, 3 | 9, 10 |
| 2, 3 | 11, 12 |

Labels 13 to 15 have weight three and label 16 is the unique weight-two mark. Some pair of complementary planes is disjoint, so every faithful realization of these maximal images has rank six as well.

## The actual hyperplane section

Write K for that six-dimensional span. In all 320 cases a test of every projective ray of K gives zero candidates for the pivot. Any such ray would have to extend the cap and its secants to all 17 known marks could not hit a nonshort already assigned to a nonpivot plane. Thus z lies outside K.

Suppose K contains t weight-three marks. It contains the four highs, nine lights and unique weight-two mark and has weight 27+3t. The hyperplane identity W(K)=24+3A(K) gives A(K)=1+t whole hosts. For each of the four highs h in K, its 12 nonpivot planes meet the other 13+t marks of K. A plane that lies in K contributes three other marks. A plane meeting K in a line supplies at most one. If p_h are whole through h, this yields 1+t ≤ 2p_h. Every whole plane contains at most two highs, and z is outside, so summing gives 4(1+t) ≤ 2 sum(p_h) ≤ 4A(K)=4(1+t). Equality forces every whole plane to be one of the six known double-maximum planes. Thus t=5. K contains exactly 19 positive marks, and its 18 external positive marks all have weight three. Every one of the 36 single-maximum planes has one further mark in K and two exterior marks.

Testing the two additional weight-three rays for the cap and compulsory secants gives 167,616 labelled K sections. For each hyperplane J of K, sum W(H)=24+3A(H) over the three ambient lifts H of J other than K. With a the number of the six known planes contained in J, the count of the 103 remaining host section lines lying in J is W(J)−2−3a. Subtract the number of the 36 explicitly prescribed single-maximum section lines contained in J. Requiring the result nonnegative for all 364 choices of J leaves 48,384 sections. The S3 permutation of the first three maxima and independent swaps in the three double-light blocks have order 48. Performing all these relabellings and all projective coordinate normalizations reduces the 48,384 sections to precisely 1,008 projective orbits on seven underlying 17-point configurations. Each 19-point orbit has precisely 48 labelled representatives. The replay reconstructs all of the candidates from integer field operations.

## Exterior constraints

Take z as affine origin in the chart with K at infinity. Let E be the set of eighteen external weight-three marks. For a maximum h, the nine single-maximum planes pair E in a perfect matching. Each relevant K mate x appears once. The difference of the two affine endpoints has projective direction h+x or h−x. Across all four maxima the same E must supply all four matchings.

In particular E spans the full affine six-dimensional chart. If a nonzero functional on K were constant on E, the zero or nonzero statuses of its evaluations at h and x must agree at every one of the 36 incidences. Their bipartite graph on the 19 marked rays is connected. Consequently either all 19 are in its kernel, which contradicts their rank, or none is. The latter yields a negative count of remaining section lines by the preceding formula.

For an additional necessary restriction, project from z to K. The 37 pivot planes give 37 pairwise skew projective lines in K. Every nonpivot plane projects injectively to a projective plane. Its projected plane meets the union of the 37 skew lines in exactly the four rays representing its four shorts, on four distinct pivot lines. Indeed an intersection ray means the corresponding nonpivot point is already in that pivot plane, so the point must be a shared short. All four lie in different pivot planes because two different intersecting hosts have at most one short in common. Every radial line through z contains at most one nonpivot short, by the cap condition. At a ray in K the number of the 72 projected nonpivot planes is exactly three times its projected short weight, plus three if the ray lies outside the partial spread. This follows by totaling the incidences on the three physical lifts other than z.

The 1,008 classes are necessary sections. They remain subject to extension to 36 simultaneous single-maximum planes, the other 30 nonpivot planes, the common pivot spread, and the full short cap.
