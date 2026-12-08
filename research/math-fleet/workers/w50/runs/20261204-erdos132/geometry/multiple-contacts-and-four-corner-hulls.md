# Saving the multiple contacts among third-distance endpoints

Let H denote the h hull corners, Y their a diameter-active vertices, I the noncorners. Assume the second length d is abundant and let e be the third length. Let t be the number of hull d-pairs, u the number of noncorners with no d-neighbor, C the other noncorners, and j=Σ_{p∈C}(k(p)−1), where k(p) is the number of d-centers through p. Thus j≤a and t+j≥h+u+1 by the [disk-contact argument](https://github.com/tharunekam/math-work/commit/8105e1ec3ac99ef6393c90cfda7c8644d17b6951).

**Inside I there are at most 2a+u−j pairs of length e.** For each y∈Y consider the actual covered sites on its circle, without assigning a site to a single chosen center. Retain the first and last angular site (or the sole site) in the hull angle at y. Every I-diameter endpoint on that circle is retained by the cosine-law argument. A point on more than one defining circle is an extreme in every list containing it: it is an endpoint of the arc cut out on that circle by the other closed disk, and the remaining circle sites all lie in this arc. This uses distinct centers and equal radii; a singleton causes no exception. The intersection arc and the hull angle have connected intersection, since both have angular length less than π. Thus all k(p) occurrences of a multiple contact appear among the retained positions. The union of the retained sets has size at most 2a−j after removing repeats. An e-pair in I, when present, is an I-diameter, so adding the u uncovered sites gives the stated bound by Hopf–Pannwitz.

Write m for the number of diameters and x=h−a. Combining with the other [pin and disk estimates](https://github.com/tharunekam/math-work/commit/f081c79a139cf4521c0844d75710e23dbcfbbe83) gives
```
m_e ≤ 19h/3−a/3+2u−j
    ≤ 13h/3+2a/3+2t−2.
```
Here u≤t+a−h−1 and j≥h+u+1−t. The two bounds 2t≤3h−a/2 and t≤3h−2a intersect at a=6h/7. On either side the last expression is at most 157h/21−2. Consequently any one-rare configuration satisfies **21(n+2)<157h**. This is a lower bound for the size of the very first convex hull.

**Arbitrary quadrilateral hulls.** For h=4, inside H there are at most 6−m−t pairs at e. Thus all e-pairs except those from H to uncovered noncorners number at most
```
(6−m−t)+8+(2a+u−j) ≤ 9−m+2a.
```
The excluded set of pairs has size at most min(4u,4+u), where u≤t+a−5 and t≤6−m. A unique diameter is [already solved](https://github.com/tharunekam/math-work/commit/031ba41192d0a8a6dc577724eec07d21ba750b78). For m=2,a=3 we get at most 19 in total. For m=3, the total is at most 20, and for m=4 it is at most 17. There cannot be any more diameter edges: the diameter bound on H is m≤4.

For m=2,a=4 the two disjoint diameters must cross, so they are the diagonals. If t=4 the hull is a square and is already solved. If t≤2 we have u≤1 and the bound is at most 19. If t=3 then u≤2 and the preliminary bound is 21. The hull in this case is cyclic: its diagonals are equal, and three consecutive sides have equal length. Indeed the triangles on the two consecutive pairs of equal sides have three equal corresponding lengths, so the two included angles are equal. With orientation chosen along the three sides, the first and last endpoints are reflections in the perpendicular bisector of the middle side. The fourth side is parallel to the middle side, giving an isosceles trapezoid, hence a cyclic quadrilateral. If the hull-to-uncovered count reaches six, u=2 and at least one uncovered site is equidistant at e from three hull corners. It is the circumcenter and has distance e from all four. Every noncorner lies strictly inside the circumdisk by strict convexity and thus is at distance strictly less than e from that center. The center cannot be an I-diameter endpoint at distance e. The I-diameter estimate saves an additional site, reducing 21 to 20. If the hull-to-uncovered count is at most five, the bound is already 20.

Therefore **every configuration on n≥20 sites with four extreme hull vertices has two rare distances**. The unrestricted small-order classifications give the same through sixteen, leaving only n=17,18,19 in the unrestricted four-corner case. This is an ordinary proof. Its rectangle and unique-diameter cases are complete at every size. [Parallelogram theorem](https://github.com/tharunekam/math-work/commit/d42493145b6a8ee01ea30c9276585bf4be35e57e).
