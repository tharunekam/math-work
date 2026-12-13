# Exact angle flux on original near-rhombic regions

2026-12-13 UTC, support for w57-erdos99-20261205. Written mathematics, not Lean-verified or independently reviewed. This is independent of CONVEX-TRACK-DEFECT-SHORTENING.md. It strengthens the local angle compatibility calculation in LOCAL-ANGLE-COMPATIBILITY.md on rhombus-dominated regions: no chart, coherent lattice phase, or smallness condition of the form epsilon R^2 is needed. There is an explicit error for faces that cannot be paired.

## 1. Exact paired-face decomposition

Take a straight-line triangulation of the convex hull of a finite one-separated original configuration, including all original sites. Assume no unit triangle. Fix L=101/100. An eligible face has all three side lengths <=L and exactly one strictly nonunit edge. If the face on the other side of that edge exists and is also eligible, it has the same unique nonunit edge, so pair the two faces. Such pairs are disjoint as faces.

For a pair, let a,b be the endpoints of the shared nonunit edge, length d in (1,L], and c,d' the opposite vertices. Both c,d' are distance one from a and b, and lie on opposite sides of their common edge. They are exactly the two distinct circle intersections, so the four vertices form a unit rhombus with common diagonal midpoint m. Put
    delta = 2 asin(d/2)-pi/3 > 0.
In each constituent triangle, the angle at the opposite vertex is pi/3+delta and each angle at a shared endpoint is pi/3-delta/2. Thus the deviations from pi/3 over the six vertex-face incidences of the pair, aggregated at its four vertices, are +delta at c,d' and -delta at a,b. This is exact, not a first-order expansion. Every remaining triangle is called unpaired.

For an interior vertex v whose incident triangles all have lengths in [1,L], each angle differs from pi/3 by less than 0.06 radians. Indeed the cosine formula bounds its cosine between (2-L^2)/(2L^2) and (2L^2-1)/2, contained in [0.47,0.53], and the absolute derivative of arccos on this interval is less than 2. The angles therefore lie strictly between 2pi/7 and 2pi/5. Since the fan sums to 2pi, exactly six triangles meet there. The total angle deviation at v is zero.

Let phi be any real vertex function supported only at such interior vertices. Sum the angle deviations times phi, grouping the paired triangles. Then exactly
    sum_pairs delta [phi(c)+phi(d')-phi(a)-phi(b)]
      + sum_unpaired F sum_(v in F) (angle_F(v)-pi/3) phi(v) = 0.     (1)
No term from outside the support is dropped: it is zero by definition. This holds for original coordinates, with no global lattice development.

## 2. Scale-free nonconcentration with a linear defect error

Fix a center z and R>=2. Require every original vertex within distance <2R of z to be interior and have a full fan of triangles of lengths in [1,L]. This is a local hypothesis on the actual triangulation, not on an auxiliary extension. Define phi(x)=R^2 f(|x-z|/R) where
    f(t)=t^2 for 0<=t<=1,
    f(t)=(2-t)^2 (5-4(2-t)) for 1<=t<=2,
    f(t)=0 for t>=2.
The value and first derivative match at both joins. The radial function is C^1; its gradient has norm <=3R and is globally 14-Lipschitz. To see the latter, the radial and tangential Hessian eigenvalues away from the joins are f''(t), f'(t)/t. On the middle interval put s=2-t in [0,1], so f'=-10s+12s^2, f''=10-24s. Their absolute values are bounded by 3 and 14 respectively, and t>=1. On the inner disk the Hessian is 2I, outside it is zero beyond the support. Integrating along straight segments, splitting at the two circle interfaces and using continuity of the gradient, proves the claimed global Lipschitz bound.

For a paired rhombus write its endpoints m +/- u and opposite vertices m +/- w. These vectors are orthogonal, |u|=d/2, |u|^2+|w|^2=1, and all four corners are within one of m. The Lipschitz gradient Taylor estimate gives
    |phi(m+w)+phi(m-w)-phi(m+u)-phi(m-u)| <= 14.
If |m-z|<=R-1, all corners are in the quadratic region, and the same bracket is exactly
    2(|w|^2-|u|^2)=2-d^2 >=2-L^2>9/10.
For |m-z|>=2R+1 it is zero.

Let I be the sum of delta over paired rhombi with midpoint distance <=R-1, O the sum over those with R-1<distance<2R+1. Let E be the sum of absolute angle deviations over all three incidences of each unpaired triangle having a vertex with phi !=0. Such a triangle has all its sides <=L by the full-fan hypothesis. Its deviations sum to zero, so subtracting the midpoint of its largest and smallest phi values bounds the absolute weighted contribution by (1/2) osc_F(phi) times the sum of absolute deviations. The oscillation is at most 3RL by the gradient bound. Hence the total absolute unpaired contribution is <=2R E (since 3L/2<2). Equation (1), nonnegativity of every delta, and the bracket bounds give
    (9/10) I <= 14 O + 2R E.                                      (2)
In particular if there are no unpaired incidences with positive weight, I <= 16 O. This is uniform at ALL available radii R, unlike the earlier approximate phase-chart estimate with epsilon R^2 small. Even when unpaired faces occur, the error is LINEAR in R rather than quadratic.

If a sequence of concentric disks has pure paired neighborhoods at the required scales, the cumulative paired-angle mass at r=R-1 is <=(16/17) times the mass at 2r+3. It cannot remain localized to the smaller disk with a zero-strain surrounding annulus. This is an exact compatibility obstruction on original coordinates. It is not a uniform lower bound on positive gaps.

## 3. Exact boundary moment identity for an entirely paired triangulated polygon

As a separate specialization, let a finite polygonal disk with a straight-line triangulation on original sites consist entirely of paired rhombi as above. The interior fan condition follows from all triangles being near. For a boundary vertex v let beta_v be its interior polygon angle (sum of incident triangle angles, allowing reflex or collinear vertices), k_v the number of incident triangles, and B_v=beta_v-k_v*pi/3. The sum of angle deviations at an interior vertex is zero. Summing the paired identity for the constant and the two linear coordinate functions gives
    sum_boundary B_v = 0,
    sum_boundary B_v v = 0
because the midpoint relation a+b=c+d' cancels each rhombus's affine bracket. For the full quadratic function phi(v)=|v-z|^2, with arbitrary z, the exact balance is
    sum_pairs delta (2-d^2) = sum_boundary B_v |v-z|^2.              (3)
Thus the right side is origin-independent and strictly positive for any nonempty entirely paired triangle-free polygon. In particular all B_v cannot vanish, and the nonzero boundary charges must have both signs.

If each boundary angle beta_v is an integer multiple of pi/3, then B_v is an integer multiple of pi/3. Each triangle angle differs from pi/3 by <0.06 and each boundary vertex has at most six triangles, since every angle exceeds 2pi/7 and beta_v<=2pi. Thus |B_v|<0.36<pi/3, forcing B_v=0, contradicting (3). Therefore a polygonal disk whose original triangulation is entirely near and paired and whose boundary angles are multiples of pi/3 cannot be triangle-free. This is a conditional ORIGINAL exact-triangle statement. More generally (3) requires a nonzero boundary charge moment even without angle quantization.

## 4. Link to true optimality and limits

The prior ORIGINAL-DELAUNAY-STRAIN-BUDGET.md and DELAUNAY-CHARGE-TRANSPORT.md establish a written O(D) total angle-deviation budget on an actual original optimizer (via true fixed-cardinality global optimality, not a selected completion). Each paired rhombus consumes 4 delta of the absolute angle deviations of its two triangles. Applying (2) in the original Delaunay triangulation therefore yields a scale-free interior angular strain localization, with the explicit contribution from unpaired faces. It remains possible that the whole O(D) budget is distributed in very small positive strains, or that unpaired faces obstruct the scale iteration. Neither an entirely paired disk with the quantized boundary nor the required contradiction to its boundary charges is forced by the known positive-density matching. The new identity does not prove the unrestricted root or change any existing Lean verification claim.
