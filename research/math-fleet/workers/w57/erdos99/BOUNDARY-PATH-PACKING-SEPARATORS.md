# Boundary packing improves disjoint directed-path extraction and separator lower bounds

2026-12-14 UTC. w57-erdos99-20261205 generation 5 bounded support. Written mathematics only. Independent of the new circulation proof, the first path-packing argument already applies to DIRECTIONAL-CAP-ESCAPE.md. The improved escape radius and terminal-return statement use RETAINED-DIAMETER-DIRECTED-CIRCULATION.md (b1229e0f0f5774ef23f0c0f354e19b120e93430c).

## 1. Local convex-boundary count

For a finite one-separated planar set A with nondegenerate convex hull P, any Euclidean closed disk B(c,R) contains at most floor(2*pi*(R+1/2)) sites of A on the boundary of P.

Proof. Assign to each such site the boundary arc of arclength 1/2 in each cyclic direction from that site. The perimeter is at least 2 (indeed any hull of diameter >=1 has perimeter at least 2). Distinct site-centered arcs have disjoint interiors in the arclength circle: each of the two boundary arcs joining distinct sites has length at least their Euclidean distance, hence at least 1. Each assigned arc has length exactly 1 and lies in B(c,R+1/2) by the triangle inequality along the boundary. These arcs are contained in the boundary of the convex intersection P intersect B(c,R+1/2): each lies in P's boundary, and every such point in the intersection is a boundary point of the intersection. If there is at least one site in B(c,R), the intersection is nondegenerate, since a neighborhood of that site intersects the interior of P. The perimeter of the intersection is at most 2*pi*(R+1/2), by perimeter monotonicity under inclusion for planar convex bodies (equivalently the Cauchy width formula). The assigned arcs contribute one length each, proving the bound. Collinear original boundary subdivisions cause no issue.

## 2. Linear-scale disjoint contact path packing

Use the retained original diameter chords of either cap theorem. Their endpoint set T has at least ceil(D) boundary sites by the planar diameter graph bound. Assume D>8 and nondegenerate hull. In the older cap theorem, take any positive integer r<=D/8; in the new mixed-cycle theorem take any positive integer r<=ceil((1-sqrt(3)/2)*D). Each p in T has a simple original strictly descending unit path of r edges from p (its first r edges suffice). It lies in the closed disk B(p,r).

Greedily select points of T, discarding all points within distance 2r of the selected point each time. By Section 1 each selection discards at most floor(4*pi*r+pi) candidates, including itself. The retained closed radius-r disks are pairwise disjoint. Thus there are at least

    ceil(ceil(D) / floor(4*pi*r+pi))

mutually site-disjoint original directed unit paths of r edges. This improves the earlier disk-area bound with denominator (4r+1)^2 to a linear denominator, and gives at least (r+1)*ceil(ceil(D)/floor(4*pi*r+pi)) distinct sites along these paths. The chosen paths may have different projection directions; this is not a common-direction statement. It gives a uniform linear-in-D lower bound on distinct path sites over all allowed r, not a quadratic lower bound.

## 3. Original contact separator obstruction

Let 0<rho<(1-sqrt(3)/2)*D. Suppose X is a set of original sites such that each connected component of the original unit-contact graph after deleting X has Euclidean diameter <rho. The new terminal-return theorem gives, for every retained terminal p, an original unit path reaching a site x with |p-x| >= (1-sqrt(3)/2)*D >rho. Stop it on first reaching distance >=rho from p. The resulting prefix lies in B(p,rho+1), by the unit length of the last step. It must hit X: otherwise both endpoints would be in one remaining unit component of diameter >=rho. This remains true when p itself is in X.

Select retained terminals greedily separated by more than 2(rho+1). The prefixes lie in disjoint closed disks, so they hit distinct sites of X. Section 1 bounds the discarded terminals at each choice by floor(4*pi*(rho+1)+pi). Consequently,

    |X| >= ceil(ceil(D) / floor(4*pi*(rho+1)+pi)).

The same proof with the older exact-chord cap theorem works for 0<rho<=D/8, since its escape distance exceeds D/8. No assumption of lattice support or generic projection is used. This is a necessary separator-size bound under original global optimality, not a sufficient condition for a shortening. It does not imply that the high-denominator matching has to intersect these paths, nor does it force an exact triangle.
