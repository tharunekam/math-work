# Two disjoint diameter pairs from a ratio of 4/3

Let D be the diameter and d the second-largest distance of an n-site planar configuration, n≥5. If its only two diameter edges are disjoint and D/d≥4/3, two positive distances each occur on at most n pairs. This strengthens near-square-two-edge-matching.md. We use its frame and incidence arguments, and supply the remaining case where the third omitted distance depends on deleting one boundary mark. The finite input settles n≤16; assume n≥17 and d=1.

The upper ratio D≥√2 is already covered. For 4/3≤D<√2 use σ=1−D²/2 and a=√(D²−1). As proved in the companion note, every point of the four-disk intersection K has radial distance R from the four-endpoint centroid satisfying

    R²+D²/4+aR ≤ (1+σ/(2a))².

Here a>22/25, σ≤1/9. If R≥1/2, the left side is at least 1/4+4/9+11/25, strictly greater than (1+25/396)², an upper bound for the right side. Thus K lies in the open disk of radius 1/2 about the endpoint centroid and has diameter strictly below 1. No two of the n−4 other sites are a unit pair.

Suppose only the diameter is rare. Count h boundary marks, j excess disk incidences, and t unit edges among the four endpoints. The companion proof gives t≤3, j≤4, h+j≥n+1−t, and J≤floor((n−1)/2) for the total number J of distances, improved to J≤n/2−1 when n is even. The h strictly convex boundary marks omit D and 1. If n is even, h≥n−6 already gives J−2≤floor(h/2). If n is odd and h≥n−5, the same holds. The concyclic-mark and defining-circle incidence contradiction in the companion note applies. It remains to treat odd n, h=n−6. Then equality forces t=3 and j=4.

## The four endpoints and junctions

The four distinct endpoints of two disjoint diameter segments form a strictly convex quadrilateral with those two segments as diagonals. Indeed one endpoint inside or on a side of the triangle of three others cannot realize a diameter, by strict convexity of the containing disks. If the two segments were opposite sides, the intersection of the quadrilateral diagonals and strict triangle inequalities give that the sum of the diagonal lengths exceeds the sum of these opposite diameter lengths. The latter is impossible.

Three of its sides have length 1 and the fourth has length x<1. Take the middle of the three unit sides as the upper base. The distances from its two ends to the lower sites are the same swapped pair (1,D). The two lower sites lie in the same open half-plane relative to the upper base, so reflection in its perpendicular bisector exchanges them. The four points have coordinates

    (−1/2,H), (1/2,H), (−x/2,0), (x/2,0),
    H=√(1−(1−x)²/4),   x=D²−1∈[7/9,1).

The second identity follows by subtracting the squared leg length from the squared diagonal. The following are the only possible disk junctions in K, with the horizontal coordinate of L negative:

    S=(0,H−√3/2),           N=(0,√(1−x²/4)),
    L=((1+x)/4−√3 H/2, H/2+√3(1−x)/4),
    R=(−L₁,L₂).

They come from the pairs of centers at the upper base, lower base, and the two legs. For the upper and lower bases the other circle intersection is outside the opposing disks. For the right leg the other intersection has horizontal coordinate (1+x)/4+√3 H/2>1 and so is outside the disks centered at negative horizontal coordinates; the left leg is its reflection. For a diagonal pair the two circle intersections are at distance √(1−D²/4) from that diagonal's midpoint. The midpoint lies within σ/(2a)≤25/396 of the centroid. Their distance from the centroid is at least 1/√2−25/396>1/2, ruling them out. The displayed four candidates are distinct and no candidate can represent two different pairs of defining circles. Since j=4, all four are genuine junctions and all four are marked. In particular every marked site has at most two incident defining circles.

## The unique diameter of K

A maximizer of distance from a fixed point y∈K, on the interior of a nondegenerate boundary arc about a center O, can only have distance 1+|O−y|≥1. For y≠O, this follows by maximizing the squared distance on the circle: its only local maximum is the point radially opposite y. For y=O, the entire circle has distance 1. Since diam(K)<1, both ends of every diameter of K are junctions.

Write W=|L−R|=√3 H−(1+x)/2 and V=|N−S|=√(1−x²/4)−H+√3/2. Then W>V throughout 7/9≤x<1. Their difference vanishes at x=1. Its derivative is

    (1+√3)(1−x)/(4H) − 1/2 + x/(4√(1−x²/4)).

Since H≥√80/9>99/100, this derivative is at most (11/4)(2/9)/(4·99/100)−1/2+1/(2√3)<0, using √3<7/4 and 1/(2√3)<3/10.

All four remaining junction-pair distances are strictly less than W. For an explicit uniform bound, write T=W/2. We have T>(17/10·99/100−1)/2>1/3. Both |N₂−L₂| and |L₂−S₂| are less than 13/25. Indeed 99/200<L₂<1/2+(7/4)(2/9)/4<3/5, 0<N₂≤1 with N₂≥√3/2, and 99/100−7/8<S₂≤1−17/20. Thus each vertical difference is strictly below 13/25<√3/3<√3 T. Each remaining squared junction distance is T² plus the square of one of those vertical differences, strictly below 4T²=W². Consequently L,R are the unique unordered diameter pair in K.

Delete L from the h marked sites. The remaining h−1 sites omit D, 1 and W, because both L and R are sites, W<1, and its unique pair in K uses L. Since h=n−6 is odd, floor((h−1)/2)=floor(h/2), and J−3≤floor((h−1)/2). The Altman–Fishburn classification supplies at least h−2 of these marks on a common circle. Omitting the two lost marks costs at most four incidences: each junction has precisely two, and an open arc contributes one. At least h+j−4=n−6>8 incidences remain. The common circle must coincide with a defining circle. Its h−2 sites have pairwise distances below 1, lie on an arc of angular width less than 60 degrees, and give at least h−3 distinct distances from one end, greater than floor((h−1)/2) for h≥11. This final contradiction proves the claim.

This is an ordinary proof using the stated finite and convex classification inputs. It imposes no auxiliary regularity assumption on the four original endpoints.
