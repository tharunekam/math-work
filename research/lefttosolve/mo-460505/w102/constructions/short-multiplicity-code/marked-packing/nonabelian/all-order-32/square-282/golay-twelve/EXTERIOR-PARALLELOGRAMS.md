# Exterior parallelograms in the one-medium and two-medium sections

Suppose the weight-twelve-pivot Golay histogram (9,0,25,3) has one or two interior media in its rank-six hyperplane H. The following requirements apply to the entire indicated section and use no particular choice of pencils.

| Number of H media | Exterior positive points | Nonpivot hosts through H positives | Nonpivot hosts having four exterior positives | Upper rank of their ternary relation matrix |
| --- | ---: | ---: | ---: | ---: |
| 1 | 24 | 39 | 33 | 17 |
| 2 | 23 | 47 | 25 | 16 |

At a pivot of weight twelve the 37 pivot hosts cover every other short point once. A nonpivot point of weight w therefore occurs in 3w further hosts. Summing their four short incidences gives 72 nonpivot hosts. Every short assigned to one of these hosts has positive weight.

In the single-medium case each maximum uses twelve separate hosts, each meeting one of the other twelve H positives and two exterior points. Among the 36 appearances, the three maximum-pair hosts were counted twice, leaving 33 distinct hosts. The lone medium meets the three maxima on three of those hosts and the other 18 exterior points on six further hosts. Each of the nine H lights exhausted its degree three on the three maxima. Thus exactly 39 hosts meet positive points of H.

In the two-medium case let Q be the unique internal host quadrangle, consisting of three maxima and A. The three maxima supply 33 distinct external hosts and Q. The remaining eight external hosts through A consist of the A–B host and seven single-center hosts. The remaining five hosts through B each meet three exterior positives. The nine H lights again exhaust their degrees on the three maxima. This gives 47 distinct nonpivot hosts through H positives.

In either case each remaining host meets H in its ordinary line at infinity. Its four exterior short points have affine dimension two. A four-point cap in an affine ternary plane is a parallelogram. To see this, normalize three of its points to 0, (1,0) and (0,1). Cap admissibility leaves (1,1), (1,2), and (2,1) as the fourth point. Each makes one and only one pairing of opposite vertices with equal coordinate sums. Consequently each remaining host contributes a signed incidence row with two entries +1, two entries −1 and zero elsewhere. Distinct selected rows have supports intersecting in at most one point, since two distinct hosts cannot share two projective points.

## Why the rank bounds use seven independent null vectors

The affine span of the exterior positive points has dimension six in both cases. In the two-medium case the three individual single-center hosts at the maxima each have three exterior points. Their affine-height-one lifts sum to a nonzero multiple of that maximum, since a zero sum would make the three short points collinear. Each of the three independent maxima therefore belongs to the direction span L of the exterior point set. Modulo their rank-three span U the 23 exterior coordinates are distinct, so they span the full three-dimensional quotient affinely. Hence L has dimension six.

In the one-medium case the six single-center hosts through the medium B similarly put B in L. On every maximum–B host the two exterior points differ by a vector in the span of that maximum a and B. Both coefficients are nonzero, since a difference along either short would violate the cap condition. It follows that all three maxima belong to L. Apply the same argument to the host of any H light and a maximum to put all nine H lights in L. The twelve Golay points span the full six-dimensional vector hyperplane.

The six physical coordinate functions and the constant function are therefore independent on the exterior point set. Each lies in the kernel of the parallelogram incidence matrix. This gives the ranks in the table. In the two-medium case projection by U maps each exterior-only plane injectively onto an affine plane. Four projected points are distinct and an affine line has only three points. Thus each of the 25 relations is determined already by its four projected positions in the 27-point quotient.

## Incidence counts on the 23-point quotient

The five pencils through Q and B already occupy five incidences at each exterior point, with one repetition on the endpoints of their four shared pairs. The A–B pair and the three maximum–B pairs have disjoint endpoint sets. Hence eight endpoints need five of the new parallelograms and the remaining fifteen need four. This accounts for all 100 new incidences.

If k(x) denotes the number of H lights whose required maximum hosts contain an exterior point x, then the graph of exterior pairs absent from all 72 nonpivot hosts has degree k(x) at x. The exterior medium x meets 27 of the 36 other positives. In H it meets all five saturated centers and exactly k(x) of the nine lights, so it misses 9−k(x) among its H neighbors and k(x) among its exterior neighbors. Each light appears on three prescribed two-exterior hosts and therefore contributes six to the sum of these degrees. The graph has exactly 27 edges.

Every affine quotient plane defined by a nonzero linear functional f and value c lifts to an ambient vector hyperplane K containing U. A cut with c nonzero misses the pivot. If W is the total short weight in K, then its exact number of internal vector hosts is (W−24)/3. Let m be the number of exterior quotient points on the cut and j the number of projected lights at infinity annihilated by f. Then W equals 15+j+3·1[f(B)=0]+3m. Subtract the number of the 47 known hosts whose unprojected short quadrangles are wholly in K. The difference is the exact number of the 25 remaining parallelograms that must lie in this affine plane. When c is zero a further 12 enters W and the difference also counts internal pivot hosts. These constraints hold before any choice of the physical lifts.

There is a local upper bound on this slice difference whenever the pivot is exterior to the slice. On an affine plane with m exterior positives, one exterior-only quadrangle needs at least four points, two need at least seven, three need at least nine, and four would need at least ten. Indeed r distinct four-element blocks of pairwise intersection at most one have union of size at least 4r−r(r−1)/2. A ternary affine plane has nine points. Thus the exact difference must lie between zero and one for 4≤m≤6, between zero and two for 7≤m≤8, and between zero and three for m=9. The lower bound of zero allows a slice with no exterior-only host.
