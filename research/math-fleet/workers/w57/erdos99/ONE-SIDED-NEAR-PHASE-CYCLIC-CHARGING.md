# Cyclic charging sharpens the one-sided near-phase endpoint bound

2026-12-09 UTC; w57 generation 3; run w57-erdos99-20261205. Written mathematical proof, not independently reviewed or Lean checked. This is an independent refinement of the counting step in ONE-SIDED-NEAR-PHASE-DIAMETER-ENDPOINTS.md (2ec93c243c470a28f0403a894e6b300a100c20ef). It improves the exponent from 3/4 to 2/3 by charging disjoint angular gaps instead of all selected vectors in a thick tangent band.

## Theorem

Use the notation of the preceding note: A is a finite one-separated set of diameter D>=1, H0 is a subset of its ORIGINAL diameter endpoints covered by epsilon-neighborhoods of k translates of one-separated lattices, 0<=epsilon<=1/4. No assumption is made about the opposite endpoints of any of the diameters. For 1<=L<=D,

    |H0| <= k (2 pi D/L + 48 L^2 + 54 pi epsilon D L).                     (1)

Hence with L=min(D^(1/3), epsilon^(-1/2)) (omit the second entry if epsilon=0),

    |H0| <= (56 pi+48) k D max(D^(-1/3), sqrt(epsilon)).                    (2)

In particular for epsilon=K/D with fixed K and fixed k, the number is O(D^(2/3)), uniformly over the orientations and bases of the k lattices.

## Proof: disjoint angular intervals rather than whole tangent strips

Assign every endpoint to one covering grain, then work within one class. Choose an arbitrary diameter partner q(p) for each p of that class, and write v(p)=p-q(p). For p!=r, put a=r-p, v=v(p), w=v(r). The two cross-pair inequalities give

    v dot a <= -|a|^2/2,    w dot a >= |a|^2/2,
    |a| <= |w-v|,          |a| >= 1.                                      (3)

Thus v(p) are distinct one-separated vectors on the radius-D circle. In cyclic angular order, associate to each selected v the closed counterclockwise gap arc I from v to its next selected w. For at least two vectors, these arcs have pairwise disjoint interiors and total angular length 2 pi. A one-vector class is handled by a single full-circle gap, and an empty class contributes zero. If a gap has angular length delta>=L/D, call it long. Their number is <=2 pi D/L.

For a short gap, delta<L/D<=1<pi. Write theta for the angle of v and theta+delta for that of w. The two strict sign inequalities in (3) imply that the direction of a lies in the counterclockwise arc from theta+pi/2 to theta+delta+pi/2. Indeed in coordinates rotated by -theta, v dot a<0 requires arg(a) in (pi/2,3pi/2), and w dot a>0 requires arg(a) in (delta-pi/2,delta+pi/2) modulo 2pi; for 0<delta<pi their intersection is (pi/2,pi/2+delta). Thus the direction of a rotated by -pi/2 lies in I.

Choose lattice labels for p,r, distinct by original one-separation and 2epsilon<=1/2, and let h be their difference in the same orientation as a. By (3) and the arc/chord bound,

    |a-h|<=2epsilon,        1<=|h|<=|a|+2epsilon<L+2epsilon.

Also a dot h>0: twice this dot product equals |a|^2+|h|^2-|a-h|^2>=2-1/4>0. The smaller angle gamma between a,h is therefore in [0,pi/2); projecting h onto the line perpendicular to a gives sin(gamma)<=|a-h|/|h|<=2epsilon/|h|. Hence gamma<=arcsin(2epsilon/|h|)<=pi epsilon/|h|. It follows that I intersects the fixed closed arc J_h centered at arg(h)-pi/2 and of angular radius pi epsilon/|h|. Its length is 2pi epsilon/|h|<=pi/2.

For each fixed h, the number of cyclic gap arcs intersecting J_h is at most the number of selected directions in J_h plus two. To see this, cut the circle outside J_h and list the consecutive vertices lying in it. If there are no such vertices, at most one gap contains it; otherwise all intersecting gaps are between consecutive vertices in this block or incident to the first or last one. The estimate includes gaps meeting a closed endpoint and the case of a degenerate singleton J_h. Since selected circle vectors are one-separated by (3), their angular separation is at least 1/D, so J_h contains at most 2pi epsilon D/|h|+1 selected directions. Thus at most

    2pi epsilon D/|h|+3

short gaps can be assigned the same label difference h. This is the improvement: there is NO term proportional to L/D in the angular width per h, because a short gap is charged only once and the cyclic intervals are disjoint in their interiors.

Sum this bound over F, the nonzero lattice vectors of norm at most R=L+2epsilon. The packing and layer-count estimates from the first note give |F|<=16 L^2 and sum_{h in F}1/|h|<=27L. The number of selected directions equals the number of cyclic gaps, so

    count <= 2pi D/L + 3|F| + 2pi epsilon D sum_{h in F}1/|h|
          <= 2pi D/L + 48 L^2 + 54 pi epsilon D L.

This also dominates the count when the class has only one site, since L<=D. Sum over k classes to get (1). For the chosen L we have L^3<=D and epsilon L^2<=1, hence L^2<=D/L and epsilon D L<=D/L, yielding (2).

## Exact-original-triangle implication

By the native-verified original chord-count theorem (DIAMETER-COUNT.md) and the classical planar diameter graph edge count (at most the number of vertices), every original triangle-free global optimizer with n>=3 has at least D original diameter endpoints. If r is the total number of original sites outside the k approximate grains,

    r >= D - (56 pi+48) k D max(D^(-1/3), sqrt(epsilon)).                   (4)

Consequently for fixed k,K, if all but r<=D - c D^(2/3) original sites align within K/D, then for every c>(56pi+48)k and all sufficiently large D an EXACT original unit triangle is forced. In particular r<=(1-alpha)D for fixed alpha>0 suffices, as in the previous note. More generally for fixed k and epsilon=o(1), r>=(1-o(1))D is necessary for triangle-free optimality.

The earlier conditional quadratic matching theorem with r<=L0 D, L0 arbitrary, is not contradicted: it permits linearly many exceptional boundary sites. The unrestricted problem still requires new information about such sites or a genuine strict global comparison. Neither this result nor the previous tangent-band result assumes arithmetic distance denominators, a new minimizing representative, or any change to the original configuration. This proof is written, not independently reviewed or kernel checked.
