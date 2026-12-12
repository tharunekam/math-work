# Sharp independent-vacancy count and interval-rank rigidity

2026-12-12. Written mathematics, not Lean checked. Extends SEPARATED-VACANCY-STRESS.md on pinned handoff f1baaa5eed1fa9d9bbeb9e4b225a8e518dbd2ece. No solution of the unrestricted Erdős 99 target is asserted.

Let Lambda = Z a + Z b, with unit vectors a,b at 60 degrees, and c=b-a. V is a finite independent vacancy set (no two holes are nearest neighbors). Displacements u on Lambda minus V have finite support. The statements below concern the original labeled points, not a changed optimizer.

## 1. Exact finite rank criterion

For each of the three unoriented axes a,b,c, on each lattice line take the bounded occupied intervals between consecutive vacancies. They contain at least one occupied site by independence. Let I be the collection of all such intervals. Introduce one real scalar x_I per interval, interpreted as the projection of the velocity onto its axis. For an occupied p, define A(p), B(p), C(p) to be the respective interval variables if present, zero otherwise. Form the finite matrix T with rows

    B(p) - A(p) - C(p) = 0

at every point in the union of the intervals. Then ker T is canonically isomorphic to the space of finitely supported infinitesimal motions with zero longitudinal projection on every occupied nearest-neighbor edge.

Indeed, projections of such a motion are constant on each occupied line component and vanish on unbounded components by finite support. Conversely any solution specifies two projections onto a,b at each occupied site and hence a unique velocity, supported on the finite union of intervals; the equation ensures the third projection is correct. All nearest-edge longitudinal differences are zero. There are at most binomial(|V|,2) interval variables: each interval has a distinct pair of endpoints, and a pair determines at most one axis. This gives an exact integer matrix test, independent of any displacement-support cutoff.

By the positive equilibrium stress of SEPARATED-VACANCY-STRESS.md (w(pq)=1 plus the number of vacant common nearest neighbors), every finitely supported infinitesimal motion with nonnegative longitudinal differences actually has all those differences zero. This follows from the finite sum of nonnegative weighted differences being zero.

If T has nonzero kernel, choose a corresponding nonzero velocity u. For any sufficiently small real t, p -> p+t u(p) is an exact one-separated packing: on occupied nearest edges d, |d+t z|^2=1+t^2|z|^2; on other edges the original distance is at least sqrt(3), and the triangle inequality gives at least sqrt(3)-2|t| sup|u|. Thus a kernel vector gives arbitrarily small genuine finite motion, not just first-order feasibility.

## 2. Sharp threshold: five independent vacancies cannot flex

Assume a nonzero finite infinitesimal motion with at most five independent holes. An active interval is one with nonzero projection. Every occupied point of it is moved and must have another nonzero axis projection (two independent projections cannot both vanish). Hence each such point lies on a second active interval of a different axis.

Fix an active interval I with endpoints v,w and supporting line L. Any other active interval crossing I at an occupied point has both endpoints distinct from v,w, and strictly on opposite sides of L: a nonparallel line through an endpoint on L could intersect L only at that endpoint. At most three holes remain. The number of pairs straddling L is at most 2, since with three objects the product of the counts on the two open sides is at most 2. Each such pair supplies at most one crossing. Therefore every active interval has at most two occupied sites.

It cannot have exactly one occupied site p. Then its endpoints are the two immediate neighbors p +/- d along its axis. Independence forces all four immediate neighbors along the other axes to be occupied: each is adjacent to one of the two holes. Any other active interval containing p would therefore contain at least three occupied sites (p and both immediate neighbors along that axis), a contradiction. Thus every active interval has exactly two sites and its endpoints differ by 3 times an axis unit vector.

Assign each interval the residue class of its endpoints in Lambda / 3 Lambda. Its two interior sites are not in that class. Intersecting active intervals cannot have the same class: the two distinct axis vectors are an integral basis of Lambda (determinant +/-1 in a,b coordinates), and lines through sites of the same residue intersect at a site of that residue. This follows by translating one endpoint to the origin and solving the two-axis linear system with unimodular matrix, with right-hand side in 3 Lambda. Hence an occupied crossing of their interiors cannot occur.

Every active residue class has at least two holes. With at most five holes, there are at most two active classes, and at least one has exactly two holes. There must be two classes if there is any active interval, since every active interval needs a crossing. The class with exactly two holes has only one possible interval. An active interval in the other class has two distinct interior sites, each requiring a crossing with that sole interval. Distinct nonparallel lines intersect at most once, contradiction. Thus T is injective for every independent vacancy set of size <=5.

Sharpness: take six holes at lattice sites of squared norm 3 around 0. They are independent. Keep the center occupied and fixed. Move only the six sites of norm 1 with velocity u(p)=Jp, where J is a quarter-turn. Each moving site's occupied nearest neighbors are its two ring neighbors, 0, and 2p; its two remaining neighbors are holes. On ring edges the velocity difference is J(q-p), and on radial edges it is perpendicular to the radial direction. All occupied nearest-edge projections vanish. Thus the nonzero displacement tJp is feasible for every |t| <= (sqrt(3)-1)/2. This is a six-vacancy example with arbitrarily small genuine motion. It is not a counterexample to diameter optimality.

## 3. Nonlinear local rigidity with support-independent radius

For any fixed independent V with injective T, there exists M0(V)>0 such that every finitely supported displacement of sup norm M<M0(V) preserving one-separation is zero, regardless of the support size.

Here are details that avoid inferring nonlinear rigidity from a mere finite-support rank test. Enclose V in a square coordinate box P={ia+jb: |i|,|j|<=R}, with a fully occupied outer two-layer band. All nearest edges with both endpoints in P minus V are included in its finite framework. Any zero-longitudinal-projection velocity on this framework restricts to an infinitesimal rigid motion on the outer band. Indeed the four full rectangular strips of width two sites are triangulated by elementary triangular faces; triangles propagate the same rigid motion across shared edges, and neighboring strips share the four corner sites of a 2 by 2 coordinate square. Thus the band is rigid. Extend the band motion by that same rigid motion to Lambda outside P. Every edge crossing the box boundary has its inside endpoint in the band. Subtracting the global rigid motion yields a finitely supported zero-projection motion on Lambda minus V, which must vanish by injectivity. Hence the original patch framework has only rigid motions in its longitudinal kernel.

Extend an arbitrary u to a field v on all Lambda by setting each hole's value to the mean of its six occupied neighbors, using independence. At a hole this agrees with any rigid-motion field. For the finite patch, the missing-edge projection linear map vanishes on the kernel of the occupied-edge projection map; by finite-dimensional linear algebra it factors through that map. There is consequently a finite C(V)>=0 such that the sum of squares of all missing-edge projections is <= C(V) times the squared projection sum on occupied edges in the patch. This is an existence result, not a numerical certificate.

Write E(v)=sum |v(q)-v(p)|^2, S(v)=sum ((q-p) dot (v(q)-v(p)))^2 on undirected nearest edges, S_occ for occupied edges. The full-lattice Korn inequality E<=24 S follows from the Fourier proof in SEPARATED-VACANCY-STRESS.md. Thus E<=24(1+C(V)) S_occ. The stress has 1<=w<=3. Finite support gives sum_occ w s=0 with s longitudinal projection; separation gives 2s+|z|^2>=0. Since |s|<=2M, we have

    S_occ <= 2M sum_occ w |s| <= 6M E(v).

Consequently E<=144(1+C(V)) M E, forcing E=0 if M<1/[144(1+C(V))]. Connectivity and finite support then force v=0. Together with section 1 this proves an exact dichotomy for every finite independent vacancy set: a nonzero interval kernel yields arbitrarily small exact motions, and a zero kernel yields a positive rigidity radius uniform over all finite displacement supports.

## 4. Uniform radius for sparse local vacancy clusters, and quantitative localization

Let B_h(r) be the coordinate square |i|,|j|<=r centered at a hole h. Call h good if |V intersect B_h(10)|<=5 and bad otherwise. Write b_bad for the number of bad holes. For each good h, the five disjoint two-layer bands at radii r=2,4,6,8,10 (layers r-1 and r) cannot all meet a hole: only four other holes lie in B_h(10). Choose an empty band and its box P_h. Its vacancy subset has at most five independent holes, hence section 2 applies. Section 3's patch argument reconstructs the six missing-edge projections at h from the occupied edges in P_h, with a constant bounded by a common C_*: there are only finitely many patterns in boxes of radius <=10 after translation. No explicit numerical value of C_* is claimed.

Each occupied edge belongs to at most 441 such boxes, since the center must lie within coordinate distance 10 of its first endpoint. For bad holes the six missing projections each have magnitude <=2M. All missing edges have exactly one vacant endpoint. Therefore

    S(v) <= (1+441 C_*) S_occ + 24 b_bad M^2.

Using the same Fourier and stress inequalities gives

    E(v) <= 144(1+441 C_*) M E(v) + 576 b_bad M^2.

If M <= 1/[288(1+441 C_*)], then E(v)<=1152 b_bad M^2. The exact weighted gap identity gives

    sum_occ (|q+u(q)-p-u(p)|^2-1) <= 3 E(v) <=3456 b_bad M^2.

In particular if b_bad=0, all such displacements vanish, uniformly in the number and placement of holes and support size. This local density hypothesis is different from the earlier pairwise distance >=3 hypothesis; neither implies the other for arbitrary V.

## 5. Original-cluster implication and limitations

Given a finite one-separated original cluster S with injective lattice labels J and displacement bounded by M, define N(S)={lambda: dist(lambda,S)<1}. For M<1 the labels J lie in N(S). Replace N(S) by S in Lambda: this is one-separated (retained sites lie outside N(S)), has vacancy set V=N(S) minus J, and displacements zero off J. For M small enough for section 4, any nonzero original displacement implies either two adjacent vacancies, or a coordinate-radius-10 box centered at a vacancy containing at least six holes. In the independent case the weighted original near-edge gap budget is <=3456 b_bad M^2: distinct labels of an original edge of length <=1.05 are nearest neighbors if 1.05+2M<sqrt(3).

Thus a nontrivial close-to-lattice cluster with independent conflict vacancies requires at least six missing labels, rather than merely the earlier two, and a spatially concentrated collection. In compatible interior replacements of an actual optimizer, such a component gives six units of cardinality gain (using the existing diameter-cover exchange theorem), so at most floor((|T|-1)/6) such mutually compatible components can occur for diameter cover T. The stronger gain is conditional on independent vacancies and small common-phase labeling, not guaranteed by the almost-unit triangles. The finite constant C_* is not evaluated; neither actual optimizer label coherence nor a violation of the gain budget has been proved. Arbitrarily small positive gaps still escape a mere energy bound. No exact universal triangle theorem, no new Lean acceptance, and no upstream submission are claimed.
