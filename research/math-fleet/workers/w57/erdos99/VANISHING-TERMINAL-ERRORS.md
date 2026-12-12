# Diameter-star obstruction at vanishing (not ultrathin) terminal error

2026-12-12. Bounded continuation of w57-erdos99-20261205, based on e37192960d7a969125272727533c005cf94962bc. Written proof, no Lean acceptance asserted. The new step removes the previous requirement epsilon=O(1/D) in DIAMETER-STAR-LATTICE-INCREMENTS.md. It gives a necessary condition on the original coordinates, not on a connected completion.

## Theorem

Let A be finite and 1-separated in the plane, of diameter D>=160. Let k be its number of unordered diameter pairs. Let Lambda_1,...,Lambda_m be arbitrary translated, rotated unit triangular lattices. For 0<=epsilon<=1/16 let b count the diameter terminals farther than epsilon from their union. Then, with absolute constants (the explicit loose choices below suffice),

    k <= (m+1)b + 5300 m (D^(2/3)+D sqrt(epsilon))
                    + 83000 m^2 (D^(4/5)+D epsilon^(1/4)).       (1)

For m=1 one can replace the last term by 5300 (D^(2/3)+D sqrt(epsilon)). Thus for fixed m and epsilon=o(1), every original triangle-free optimizer has b >= D/(m+1)-o(D), using W57.ChordCount.exists_connected_core_with_many_diameters, pinned native 47478956837, which gives k>=D in original coordinates. The conclusion is uniform in grain rotations and shifts.

## 1. Robust inverse-circle count with a growing error radius

Let P consist of both signed vectors of all diameter chords. The midpoint inequality in DIAMETER-STAR-LATTICE-INCREMENTS.md gives that distinct ordered chords have distinct vectors and that P is 1-separated. For completeness if w,z have midpoints p,q, the opposite cross distances give |p-q +/- (w+z)/2|<=D. Summing squares yields |p-q|<=|w-z|/2, so each corresponding endpoint distance is <=|w-z|; if <1 both endpoints coincide.

Fix t with 0<|t|<=D, and count ordered pairs (w,z) in P with d=z-w, 1<=|d|<=D, and |d-t|<=r=4epsilon<=1/4. If any pair exists then |t|>=3/4. For a fixed d the two possible starting points are

    w_+(d),w_-(d) = -d/2 +/- sqrt(D^2-|d|^2/4) J(d/|d|),

where J is a right-angle rotation. The corresponding two points for t also lie on the radius-D circle. For each sign,

    |w_sign(d)-w_sign(t)| <= r/2 + r/(2 sqrt(3)) + 2D r/|t|
                           <= 3D r/|t|.

The first two terms bound the midpoint and square-root radius changes (rationalize the latter using |d|,|t|<=D); the third follows from |d/|d|-t/|t||<=2|d-t|/|t|. Set R=3D r/|t|. A radius-R ball centered on the radius-D circle intersects that circle in an arc of length <=pi R, including the case R>=2D (entire circle). For R<=2D the length is 4D arcsin(R/(2D))<=pi R. Along an arc, successive points of P require arc distance >=1, so each ball contains at most 1+pi R points. For each such w there is at most one z in the radius-r ball about w+t, because 2r<=1/2. Therefore the total multiplicity of t is at most

    2 + 6 pi D r/|t| <= 2 + 80 D epsilon/|t|.                    (2)

Unlike the prior multiplicity-two bound, (2) remains useful when D epsilon diverges. It uses arc length rather than the area of an inverse-image ball.

## 2. Uniform translated-lattice reciprocal count

In any translate of a 1-separated lattice, for L>=2, at most 16 L^2 sites have norm <=L+1/4 (disjoint radius-1/2 disks in a radius-(L+3/4) disk). The sum of 1/|t| over sites with 3/4<=|t|<=L+1/4 is at most 64 L. Indeed the |t|<1 shell has at most 9 sites, contributing <=12; for each integer j>=1 the shell j<=|t|<j+1 has at most 4((j+1.5)^2-(j-.5)^2)=16j+8 sites by disjoint half-disks, so contributes <=24. Summing at most ceil(L+1/4) such shells yields <=12+24(L+1.25)<=64L. All bounds also hold for arbitrary separated finite subsets.

## 3. Good-bad diameter stars

Assign each nonexceptional terminal one nearest label on one chosen grain. In each star centered at a bad terminal and for each fixed grain, order its good neighbors of that grain by angle and mark the successive gaps. The angular-block lemma from DIAMETER-STAR-LATTICE-INCREMENTS.md says these gap interiors are disjoint across all distinct bad centers for a fixed grain on the direction circle of circumference pi. To recall its geometric content, all diameter terminals are strictly exposed; any two diameter segments without shared endpoints cross, since otherwise the crossing diagonals of their convex quadrilateral would have total length greater than 2D. A chord not incident to a star center x that meets two star rays has direction outside their closed short unoriented angular interval: its direction is b v-a u with a,b>0, and the cross products with u and v rule out either sign lying in their positive cone. Consequently star intervals of good-bad chords for distinct bad centers cannot contain one another's endpoints and have disjoint interiors. Each star spans at most pi/3 by the diameter bound. Within one grain the marked gaps therefore have total angular length <=pi.

Orient the two chords in each gap out of the bad center. Their signed difference d has norm <=D times gap angle, hence the sum of all |d| per grain is <=pi D. For short gaps |d|<=L, t is the difference of the two good labels in the grain's difference lattice. Its error is <=2epsilon<=r and |t|<=L+1/4. No ordered pair (w,z) is counted twice. Apply (2) and section 2. The number of short gaps is <=32L^2+5120D epsilon L. Long gaps number <=pi D/L.

Choose L=min(D^(1/3),epsilon^(-1/2)), interpreting the second entry as infinity when epsilon=0. Then 2<=L and L+1/4<=D. Also L^2<=D^(2/3), epsilon L<=sqrt(epsilon), and D/L<=D^(2/3)+D sqrt(epsilon). Thus marked gaps per grain number <=5300 (D^(2/3)+D sqrt(epsilon)). Since a bad vertex with d_j good neighbors on grain j contributes max(d_j-1,0) gaps, good-bad chords number at most m b plus m times this bound. Bad-bad chords number <=b by the planar diameter-graph bound (Hopf-Pannwitz, as used in the preceding proof).

## 4. Good-good pairs with arbitrary grain orientations

Color the signed good-good diameter vectors by ordered grain pair (i,j), and sort each color list by polar angle, omitting the wraparound gap. Its total successive increment length is <=2pi D. For successive w,z with |d|<=L, the midpoint inequality bounds each corresponding original endpoint difference by |d|. Their label differences a in the first grain's difference lattice and b' in the second have norms <=L+2epsilon, and t=a-b' satisfies |d-t|<=4epsilon and |t|<=L+1/4. An ordered pair (w,z) occurs at most once. To bound the number of possible t, it is safe to count all representations (a,b'), which can only overcount the distinct t. There are <=16L^2 choices of a. For fixed a, the t values lie in a translate of the negative second lattice; restricting to 3/4<=|t|<=L+1/4 gives <=16L^2 values and reciprocal sum <=64L. Thus across representations the number of t is <=256L^4 and reciprocal sum <=1024L^3. By (2), short gaps per color number <=512L^4+81920D epsilon L^3. Long gaps number <=2pi D/L. Add 1 for the first vector of a nonempty list.

Choose L=min(D^(1/5),epsilon^(-1/4)), with infinity at zero error. Then L>=2, L+1/4<=D, L^4<=D^(4/5), epsilon L^3<=epsilon^(1/4), and D/L<=D^(4/5)+D epsilon^(1/4). The list length is <=83000(D^(4/5)+D epsilon^(1/4)). Sum over at most m^2 colors, dropping the factor 1/2 from signed counting. This proves (1). For m=1, all t lie in a single difference lattice, so the estimates in section 3 apply with total angular length 2pi rather than pi and an added 1. The same constant 5300 suffices.

## 5. Corollaries and scope

For fixed m and epsilon=o(1), all error terms in (1) are o(D). This improves the former ultrathin epsilon<=1/(100D) regime to arbitrarily slowly vanishing errors. In particular, choosing a sufficiently small fixed epsilon_m>0 and then D sufficiently large makes the sum of the error terms <=D/2. If k>=D this implies b>=D/(2(m+1)), and hence

    sum_{x diameter terminal} dist(x, union of grains)
       >= epsilon_m D/(2(m+1)).

The number of diameter terminals is <=pi D: they are distinct exposed hull vertices, consecutive distances >=1, and the hull perimeter <=pi D. Thus the average original terminal error has a positive lower bound depending only on m. Equivalently one cannot have aggregate terminal label error o(D) using a bounded number of unit triangular lattices. This is stronger than an exact-membership obstruction and avoids imposing ultrathin bounds on every good terminal. It gives no lower bound of order n for interior errors.

Inputs: original verified chord count 47478956837; Hopf-Pannwitz planar diameter graph bound; elementary circle and lattice geometry. This is a written extension, not a new Lean proof. It does not show original optimality forces small terminal errors, does not exclude the arithmetic nonunit matching, and does not prove the root. The next obligation is to obtain aggregate o(D) terminal coherence from true optimality, or exploit the necessarily positive error in a strict global shortening exchange.
