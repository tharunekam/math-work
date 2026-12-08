# Three matched diameter pairs force a pair with three cross lengths

Let finite planar S have diameter D>0 and a conjugation-stable F25 place with Frobenius residue conjugation. In a normalized integral top chart, mark any t pairs of sites at distance D, where endpoints of each marked pair have the same digit and different pairs have different digits. Consider the graph on the marked pairs which joins i and j when the four distances between their endpoints take at most two values.

**This graph is triangle-free.** In particular at least binom(t,2)−floor(t²/4) pairs of marked diameters each realize three or more positive cross lengths between their four endpoints. The claim applies to any number of marked diameters and to collinear as well as noncollinear residue digits.

## Rigidity of one two-length pair

Write endpoints as z_i±u_i and z_j±u_j. The half-vectors have the same real length r=D/2. The two vector directions cannot be physically parallel. If they were, choose signs so u_i=u_j. Then the mean of the squared lengths of (z_i−z_j)+2u_i and (z_i−z_j)−2u_i would equal |z_i−z_j|²+D²>D², since the centers have distinct residues. This contradicts the diameter bound.

By MATCHED-NORM-THREE.md the corresponding leading vectors after common real scaling by λ are equal up to sign, and the residue of z_i−z_j is perpendicular to their common direction. Take signs to make the two leading vectors equal. For a triangle in the graph this can be done simultaneously at all three sites. The vectors u_i+u_j and u_i−u_j are nonzero and perpendicular because the original lengths are equal.

In the two-by-two square-length table, a pair of opposite entries must be equal. To see this, if there were two colours and neither opposite pair were equal, the two equal pairs would be the two rows or the two columns. Both endpoints of one segment would then be equidistant from the two endpoints of the other, making the equal-length segments perpendicular. This is impossible over the stable place: after scaling, their nonzero residue vectors have the same norm, and perpendicular vectors for x²+2y² have norm ratio twice a square, which is a nonsquare in F5. The one-colour case also has opposite equalities.

Set d=z_i−z_j. Equality of an opposite pair says either d is perpendicular to u_i+u_j or d is perpendicular to u_i−u_j. The latter would make d parallel to u_i+u_j. The sum has leading vector 2 res(u_i/λ), nonzero in the chosen common direction. Parallel physical unit directions are parallel in the residue plane, whereas the residue of d is perpendicular to this nonisotropic direction. This is a contradiction. We have proved d is perpendicular to u_i+u_j and hence **parallel to u_i−u_j**.

## A hypothetical triangle

Take three graph vertices. Their three oriented u_i are distinct points on the circle of radius r. They are noncollinear. For each pair write z_i−z_j=t_ij(u_i−u_j). Add the first and second edge of the triangle and compare with the third. The two chord vectors are linearly independent, so all three t_ij equal a single number t. Thus z_i=c+t u_i for a common point c. Distinct digit centers give t≠0. Reverse all three u_i if necessary to arrange t>0. The six physical sites are c+(t+1)u_i and c+(t−1)u_i.

Write b_ij=(u_i·u_j)/r² for the normalized inner product. For each pair its squared lengths, after division by 2r², are the following three numbers:
$
(t+1)^2(1-b_{ij}),\qquad (t-1)^2(1-b_{ij}),\qquad
(t^2+1)-(t^2-1)b_{ij}.
$
The last value occurs at both mixed endpoints. The first two differ because t>0 and b_ij<1. With at most two true lengths, the last must equal one of those first two. After cancellation this gives either (t+1)b_ij=t or (t−1)b_ij=t.

The second equality must occur for at least one pair. Otherwise all three off-diagonal inner products of the unit directions would equal α=t/(t+1), strictly between zero and one. Their Gram form on coefficients a_i is (1−α) times the sum of squares plus α times the square of the sum. It is positive definite, impossible for three vectors in the plane.

For a pair with (t−1)b_ij=t, the inequalities |b_ij|≤1 and t>0 force t<1. Thus b_ij=−t/(1−t). Its two outer endpoints have squared distance
$
2r^2(t+1)^2/(1-t)\le D^2=4r^2.
$
So t²+4t−1≤0, and in particular 0<t<1/3. Every off-diagonal normalized inner product is now either t/(t+1) or −t/(1−t), both of absolute value strictly less than 1/2. The three unit directions cannot satisfy any nontrivial linear relation: choose a coefficient of maximal absolute value and take the inner product with its unit direction. The other two terms have total absolute value strictly smaller. This contradicts dimension two and proves that the graph has no triangle.

The pair count follows from Mantel's theorem. Directly, for any edge uv in a triangle-free t-vertex graph one has deg(u)+deg(v)≤t. Summing over edges gives sum of squared degrees ≤t|E|. Cauchy–Schwarz yields 4|E|²≤t²|E|, so |E|≤floor(t²/4).

## A linear bound on the number of two-length rectangles

By MATCHED-NORM-THREE.md, every connected component of the two-length graph containing an edge lies on one residue line, so it has at most five vertices. Applying the triangle-free edge count separately to components of sizes 1,2,3,4,5 gives maxima 0,1,2,4,6 respectively. Each is at most six-fifths of the number of vertices. Hence the **total** number of rectangles with at most two true lengths is at most floor(6t/5). Consequently at least binom(t,2)−min(floor(t²/4),floor(6t/5)) rectangles each realize at least three genuine cross lengths. This bound grows quadratically in the number of marked diameters with only a linear allowance for exceptional rectangles.
