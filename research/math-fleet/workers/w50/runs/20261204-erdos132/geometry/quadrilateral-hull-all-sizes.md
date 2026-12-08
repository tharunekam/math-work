# All quadrilateral convex hulls, including the last seventeen-site case

Every finite planar set A of n≥5 sites whose convex hull has exactly four extreme vertices has at least two distinct positive distances of unordered multiplicity at most n. The direct geometric argument covers n≥17. The smaller sizes use the previously recorded classifications, including the Amit–Claude seven-distance result at 15 and 16. No shape or arithmetic condition is imposed on the four corners or the remaining sites.

The [preceding theorem](https://github.com/tharunekam/math-work/commit/ac32af92b1954b073154cd993ff4620dfeb53ac7) leaves only n=17. Assume only the diameter D is rare. Let d,e be the second and third lengths, let m be the number of diameter pairs, a the number of their endpoints, t the number of hull d-pairs, u the number of noncorners incident to no d-edge, and j the number of repeated d-circle contacts. Write q for the number of e-pairs between the hull and those u uncovered sites. The established estimates are
```
  m_e ≤ (6−m−t)+8+(2a−j)+q ≤ 9−m+2a+(q−u),
  q≤min(4u,4+u),   j≥5+u−t,   j≤a.
```
The first bound uses, in order, hull pairs, the angular bound of two e-neighbors per hull pin among covered sites, and the diameter bound inside the noncorners. An uncovered site has no e-neighbor among the noncorners. Since m_e≥18, the sole remaining diameter graphs have m=3,a=4 or m=2,a=4.

**Three diameters.** To reach 18 one needs q−u≥4, hence u≥2. Since t≤3 and u≤t−1, equality forces u=2, t=3; all remaining hull edges have length d. A diameter star would put three equilateral d-separated sites at distance D from its center, but their only circumradius is d/√3. Thus the three diameter edges form a path. Its two disjoint edges cross and are the two diagonals, while the third is a side. The remaining three sides have length d. Equal diagonals and three equal consecutive sides make an isosceles trapezoid and hence a cyclic hull (the two triangles on consecutive equal pairs of sides are congruent, or use reflection across the middle side's perpendicular bisector). Since u=2, neither uncovered site can see three corners at e: it would be the circumcenter, and a second uncovered site is then impossible by the convex-weight squared-distance identity in the preceding theorem. Thus q−u≤2, a contradiction.

**Two disjoint diameters.** Again they are the diagonals. For u=0 the bound is at most 15. The case u≥2 was already reduced to at most 17 in the preceding theorem, including the [square case](https://github.com/tharunekam/math-work/commit/d42493145b6a8ee01ea30c9276585bf4be35e57e). Thus u=1 and q=4. The unique uncovered site O is the circumcenter of the four corners, with radius e. The upper bound for m_e is now exactly 18. Equality forces all 4−t remaining hull sides to have length e and j=6−t. In particular 2≤t≤4. The case t=4 is a square. A cyclic quadrilateral with equal diagonals has a pair of equal opposite sides: if the consecutive positive central gaps are α,β,γ,δ, equality of the diagonal chords implies α+β=β+γ or α+β=2π−(β+γ), that is, α=γ or β=δ. When t=2 the sides are two d's and two e's. The other opposite pair must then also be equal, giving a cyclic parallelogram, a rectangle. This case is already settled.

It remains t=3. Normalize e=1. Every central gap of the hull corners is strictly less than 180 degrees. The circumcenter O is in their convex hull, and a gap of exactly 180 would give a third diametral side of the unit circle, whereas the two diagonals are the only longest pairs. The side of length e=1 therefore has gap 60 degrees. The three equal d-sides each have gap 100 degrees. Their centers on the unit circle can be written at angles 0,100,200,300 degrees. Equality requires j=3.

There is no common noncorner d-contact for opposite corners. Each opposite pair is a diameter whose endpoints have no other diameter partner. All other sites are in their common d-lens; either circle junction is the unique upper or lower point of the lens and hence extreme even after adding the two centers. Thus a repeated contact comes only from two adjacent corners. A triple would contain opposite corners, and an adjacent pair has at most one common contact in the hull half-plane. Consequently j=3 requires contacts for three distinct hull sides.

For each of the three long sides the common d-contact would be the inward equilateral apex. Writing coordinates on that side's perpendicular bisector with outward radial unit vector through the midpoint, its signed coordinate is
```
    cos 50° − √3 sin 50° = −2 sin 20°.
```
Thus the three possible apices have radius 2 sin 20° about O and their pairwise smaller angular separations are 100°,100°,160°. The least distance between them is
```
    4 sin 20° sin 50° = √3−2 sin 20° > 1.
```
For the strict inequality use sin 20°<π/9, π<22/7, and √3>12/7, giving a lower bound greater than 64/63. No two noncorners can be this far apart: noncorners do not realize D or d, so all their distances are at most e=1. At most one long side can supply a common contact; the single short side contributes at most one more. This contradicts j=3.

Together these cases give the statement. This is a conventional geometric proof. The global finite conjecture and a full native proof of this family remain open. The unconditional triangular family was proved [separately](https://github.com/tharunekam/math-work/commit/ef09b011a8fe1574fdf48ca8b494263faa817af7).
