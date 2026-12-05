# When a noncoplanar quadruple must generate the whole space

In a finite linear space whose lines have size k and whose noncollinear triangle hulls all have size m, assume k<m<v, where v is the number of points. Set s=(m−1)/(k−1) and t=(v−k)/(m−k). If t<1+s(s−1), then every noncollinear triangle together with any point outside its plane generates the whole space. This implication uses neither a group action nor a projective representation. At the 133-point and 2,187-point parameters it removes a separate global-generation requirement from the construction search.

| v | k | m | s | t | Lower bound for a nonplanar closed set | Upper bound for a proper closed set |
|---|---|---|---|---|---|---|
| 133 | 3 | 13 | 6 | 13 | 63 | 27 |
| 2,187 | 3 | 27 | 13 | 91 | 315 | 183 |

Here a closed set contains each source line determined by any two of its points. Equal plane sizes imply that a plane containing a noncollinear triple equals the hull of that triple. Two distinct planes can therefore meet in at most one line. A line and a point off it determine a unique plane. At any point of a plane exactly s lines partition the other points of that plane into sets of size k−1. The planes on any line partition the points outside the line, with m−k points in each part. There are exactly t such planes.

**Upper bound.** Let F be a nonempty proper closed set. Choose x in F and O outside F. Join each line d of F through x to O. The resulting planes all contain xO, and distinct d give distinct planes. Otherwise one plane through O would contain two distinct lines of F through x. The point x and one further point on each line give a noncollinear triple in F whose hull is that plane, forcing O into F. The number of such lines of F is at most t. Partitioning F away from x gives |F|≤1+(k−1)t.

**Lower bound.** Suppose F contains a plane P and a point B outside P. Fix x in P. Each of the s lines in P through x spans a plane with B. Each of these planes lies inside F by closure. Two distinct such planes cannot coincide, since their coincident plane would contain a noncollinear triple in P, and hence equal P despite containing B. All contain the line xB. Their complements of xB are disjoint, since any further common point would give coincident planes. It follows that |F|≥k+s(m−k)=1+(k−1)(1+s(s−1)).

Given a noncollinear triple and a point off its plane, their hull meets the lower bound. If that hull were proper it would meet the upper bound. The displayed strict condition makes the inequalities incompatible. The four points are distinct, and no plane can contain all four by uniqueness of the plane through the triple. Thus they satisfy the registered four-generator predicate. The strict threshold can be attained by ordinary projective 4-space over a finite field, where a 3-dimensional hyperplane is a proper nonplanar closed set.

For the 2,187-point search it is now enough to construct a Steiner triple system in which every noncollinear triangle generates exactly 27 points. The parallel requirement then holds automatically: each point of a plane off a line lies on 13 lines in the plane, exactly three of which meet the given line. Likewise, for the 133-point search the corresponding parallel multiplicity is 6−3=3. The equal-size triangle-hull condition is still outstanding. A candidate with many 27-point planes but some smaller or larger triangle hulls does not meet it.
