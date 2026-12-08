# Two disjoint diameter edges near the square

Suppose a finite planar set with n≥5 sites has exactly two diameter pairs, and the pairs have disjoint endpoints. If its diameter D is at least 11/8 times its second-largest distinct distance, the configuration has at least two positive distances of multiplicity at most n. This is an ordinary proof of a sufficient condition for the finite part of Erdős 132. The result uses the lower-order catalogue for n≤16 and the convex few-distance classification for n≥17.

Normalize the second distance to 1. If D>√2 the four cross edges cannot all have length at most 1 by the squared midpoint bound. At D=√2 the two edges are the diagonals of a unit square, already covered in equality-square-and-cap.md. Assume 11/8≤D<√2 and denote the four endpoints by E. Write their coordinates, relative to the average of the four endpoints, as −m/2±v and m/2±w. Here |v|=|w|=D/2 and m is the displacement between diagonal midpoints. Put σ=1−D²/2 and a=√(D²−1)>0.

## A bound for every site in the four unit disks

Each of the four numbers |m±v±w|² is at most 1. Averaging opposite choices of both signs gives 2|v·w|≤σ−|m|². Averaging over each sign separately gives 2|m·v|,2|m·w|≤σ−|m|². For every vector z,

    max(|v·z|,|w·z|) ≥ a |z|/2.

Indeed vvᵀ+wwᵀ has eigenvalues D²/4±|v·w|, as seen along v+w and v−w. Its smaller eigenvalue is at least (D²−1)/2. The maximum of two squares is at least their mean. Applying the bound to z=m shows |m|≤σ/a.

Every other site lies within unit distance of each endpoint. A point z in these four disks has distance at most 1+|m|/2 to each of the four nominal endpoints ±v,±w. With R=|z| this yields

    R² + D²/4 + aR ≤ (1+σ/(2a))².

In the stated range a>15/16, σ≤7/128 and the right side is strictly below (103/100)². If R≥7/16, its left side is at least (49+121+105)/256=275/256, larger than (103/100)². Thus any two nonendpoint sites have distance strictly below 7/8. On the other hand the squared midpoint identity gives that the sum of the four cross squares is 2D²+4|m|². The other three squares are at most 1, so each individual cross length is at least √(2D²−3)≥√(25/32)>7/8.

At least one cross length is strictly below 1. If all four were 1, subtracting their equations gives m·v=m·w=v·w=0. The nonzero orthogonal vectors v,w span the plane, so m=0, then D=√2. Consequently at most three endpoint pairs have distance 1 and every pair of nonendpoints omits three distinct lengths: D, 1 and one of the shorter cross lengths.

## Boundary marks and the contradiction

Set K equal to the intersection of the four closed unit disks about E and let h count the nonendpoints on its boundary. It has interior when it contains two distinct sites, by strict convexity of each disk. For each marked boundary site x let t_x be the number of defining unit circles through it, and let j be the sum of t_x−1 over the h marks. Then j≤4. In detail, on a fixed defining circle each other disk cuts out a closed arc of length less than π, or a singleton. Their common intersection is empty, a singleton, or a single closed arc: between any two points of a nonempty intersection their unique shorter arc belongs to each constraint. The positive-length arcs form the boundary of K, with one junction for each such arc. At a junction two positive-length arcs meet. Each remaining defining circle can touch K at only one point and hence adds at most one excess incidence. This proves j≤4 even when some junction has three or more contacts.

Suppose D is the sole rare distance and n≥17. Let J count all distances. Counting the two diameter edges and at least n+1 edges of each other color gives J≤(n−1)/2 for odd n and J≤n/2−1 for even n. The unit distance has at least n+1 edges. All except at most three lie between the endpoints E and the marked boundary of K. Therefore h+j≥n−2 and h≥n−6. The h marks are in strictly convex position, since each supporting tangent of any defining circle at a marked point meets that disk only there. Their distances omit at least three colors, so they use at most J−3≤floor(h/2) distances. The Altman–Fishburn classification gives at least h−1 of these h points on a single circle Γ.

Removing a single mark discards at most four disk incidences. The marks on Γ thus give at least h+j−4≥n−6>8 incidences with four defining circles. Two distinct circles meet at most twice, so Γ must be one of these unit circles. The h−1 concyclic marks have pairwise distances less than 7/8, hence lie on an arc shorter than 60 degrees: fixing any marked point places them in an arc of width less than 120 degrees, and the extreme chord then has width less than 60 degrees. The distances from either end of the occupied arc to all h−2 other sites are strictly increasing, contradicting the bound floor(h/2). This proves the result.

The radial inequality also works without fixing 11/8. For 1<D<√2, let R₀ be the nonnegative root of R²+aR+D²/4=(1+σ/(2a))². The same proof applies whenever 2R₀<min(1,√(2D²−3)), with the square root real. The simple rational bound above supplies exact arithmetic and leaves strict slack at its endpoint.
