# What the nine-site residue sieve leaves

The ten-site theorem in `essential-terminal-ten-site-classification.md` uses a direct finite search followed by the common-reflection argument. At nine sites the same search and isomorphism tests give five graph types outside a star or a two-by-two component. Three of them already contradict elementary two-placement geometry. The other two comprise seven unchanged anchors and two moved sites. The frozen-hub type is realized by the sharp exact example in `essential-terminal-nine-site-sharpness.md`. The marked-hub type remains undecided.

## The five types

In this table all unlisted incidences are frozen. A doubled pair means two distinct nonadjacent sites with the same marked neighbours.

| Type | Marked incidences | Disposition |
|---|---|---|
| Wheel | A universal vertex over two disjoint K₂,₂ components | Impossible by the four acute rim angles |
| One isolated vertex and marked hubs | Two marked hubs share two common neighbours; each also has two private neighbours | Open |
| One isolated vertex and frozen hubs | Two frozen hubs share two common neighbours; each also has two private neighbours | Realized |
| Three hubs | Three mutually frozen hubs; each pair has two private common neighbours, all six intermediates frozen to one another | Impossible by the three radical axes |
| Two components | Two disjoint K₂,₂ plus an isolated vertex | Impossible by the signed ratio product |

The nine-site residue calculation returned 72 surviving labelled exceptional outcomes in the minus form and 552 in the plus form. Exhaustive graph-isomorphism backtracking, first partitioned by degree and neighbour-degree multisets, gave the five types with population 72, 240, 192, 96 and 24 in the displayed order. Relabelled exact adjacency lists are in the companion JSON. These populations depend on the chosen anchored enumeration.

## A marked wheel cannot occur

Suppose a marked hub is joined to a marked four-cycle. Each of the two rim diagonals is frozen by marked K₄ exclusion. Around the hub, first normalize the original radial vectors by √x and the image radial vectors by √(hx). The four radii and all four rim chord lengths are now the same powers of two in both placements. Both rim diagonals strictly increase, or both strictly decrease.

In a triangle all of whose side lengths are powers of two, the angle between the two radial sides is acute, zero or π. In fact, if the two radii are unequal, their chord cannot exceed the larger (the next doubled length exceeds their sum), giving positive cosine. If they are equal, any chord exceeding that radius is exactly the diameter. In the latter case antipodality is preserved in the other realization. A rim vertex and its negative then have fixed norm and a fixed neighbouring cross inner product, which fixes the diagonal from that rim vertex to the opposite one. This contradicts the stipulated strict change.

In all other cases the shorter signed angular increments on the rim have absolute values <π/2. Their sum around the four-cycle is a multiple of 2π of absolute value <2π, hence zero. Lift the four directions to real angles a₁,b₁,a₂,b₂ in this cyclic order. All absolute cross gaps |a_i−b_j| are fixed between the two placements. Their sums along two rim edges show each diagonal angular gap is strictly below π. The identity

    2(a₁−a₂)(b₁−b₂)
    = (a₁−b₂)² + (a₂−b₁)² − (a₁−b₁)² − (a₂−b₂)²

fixes the product of the two absolute diagonal gaps. For fixed positive radii, chord length strictly increases with angular gap on [0,π]. Both diagonal gaps must change strictly in the same direction. Their nonnegative product therefore changes strictly, including if one was initially zero (use the direction of increase). Contradiction.

## Two separate two-by-two components and a frozen origin

Take the global isolate as origin O. For either frozen pair A₁,A₂ in the first K₂,₂, a marked edge in the second component is frozen to O,A₁,A₂. If these three were noncollinear, align them and trilaterate both endpoints, contradicting the change of that edge. Thus the two pairs in the first component lie respectively on two lines through O. All their radial norms and both within-pair distances are preserved. In the two placements their signed radial coordinates along the two lines can therefore be chosen equal, denoted a₁,a₂,b₁,b₂. All are nonzero and the two members of each pair have distinct signed coordinates.

If c and c′ are the two cosines between the oriented lines, the four changed squares are a_i²+b_j²−2c a_i b_j and a_i²+b_j²−2c′a_i b_j. The common factor h≠1 makes a_i/b_j+b_j/a_i constant for all four pairs. Every a_i b_j has the same sign, since (h−1)|A_i−B_j|²=2(c−c′)a_i b_j. Therefore the magnitudes |a_i| are distinct within their pair, and likewise for |b_j|. The four ratios give at least three different nonzero real numbers (minimum, maximum and an intermediate magnitude). The equation t+1/t=C has at most two. This proves impossibility.

## Three hubs and the radical axis

Align the six mutually frozen intermediates. Each of the hubs p,q,r must move, since it has a marked edge to this fixed set. Its frozen leaves lie on the perpendicular bisector L_p of its two positions, and its marked leaves lie on the Apollonius circle S_p from the ten-site proof. The two leaves marked precisely to p,q give the two distinct intersections of S_p,S_q. They are both frozen to r, so their joining line is L_r. The three circles are pairwise distinct, and the three lines are pairwise distinct because the frozen/marked incidence patterns differ. Since L_p,L_q,L_r are the three radical axes, they are concurrent or parallel. This also follows by subtracting the monic circle equations in pairs.

In the parallel case there is a common perpendicular direction, and each hub changes only that coordinate. Preservation of all three hub–hub distances therefore preserves the three mutual one-dimensional distances of the varying coordinates. All three changes come from the same translation along the perpendicular or a reflection in a common parallel line. The latter makes all bisectors identical. For a translation t and a leaf y frozen to r, the squared-distance increment to hub p is 2(p−r)·t and similarly to q. As both edges to p,q are marked, both increments have the fixed strict sign of h−1. This requirement cannot hold for every r among three scalars p·t,q·t,r·t.

In the concurrent case use the concurrence point O as origin. Each hub preserves its norm and the three pairwise mutual distances, so their vector Gram matrix is fixed. There is a single orthogonal map carrying the labelled triple to its image even if the vectors fail to span the plane. A reflection is excluded by the distinct bisectors, and the identity is excluded by moved hubs. Write the resulting rotation as R_{2α} with sin α≠0. The bisector of hub r is the line spanned by R_α r (no hub is O). A fixed leaf on that line is y=sR_α r with s≠0 because it has two marked spokes. For any other hub p the squared increment to this leaf is a fixed nonzero multiple of s sin(α) det(r,p), as follows by rotating all vectors back through α. Thus det(r,p) and det(r,q) must have the same sign. This condition on each of three rows of the nonzero off-diagonal skew sign matrix is impossible: a choice of sign for one row forces the other two rows to have its opposite sign, making their mutual entries equal instead of opposite.

## The remaining seven-anchor models

For each surviving graph the seven non-hubs form a frozen clique. After aligning it, both hubs have different bisectors. The isolated point is their intersection. The two private neighbours of each hub are the two intersections of its Apollonius circle with the other hub's bisector. The two common neighbours are the intersections of the two circles. All seven possible locations in the two-line/two-circle intersection count must be occupied; the case split is exactly whether the hub–hub edge itself changes. The frozen-hub example realizes all seven locations on three rays at angles 0°, 60°, 120°. The possible marked-hub configuration must satisfy these same incidences as well as the additional changed hub–hub distance.
