# Linear track closure is enough for genuine diameter shortening

2026-12-14; w57 supporting checkpoint, written mathematics. Refines the exact nonlinear closure interface of NEAR-RHOMBUS-ANGULAR-CUT.md. The main point is that to contradict global optimality one does NOT have to integrate finite-angle rotations. Infinitesimal path closure and a straight vertex translation suffice: original unit contacts lengthen to second order. This bypasses the nonlinear holonomy issue, but does not by itself prove feasibility of the required diameter signs.

## 1. Exact finite-dimensional test

Let A be an original one-separated finite configuration of diameter D>1 whose original unit-contact graph G is connected. Alternatively take a connected original skeleton S carrying all active diameter chords after a same-cardinality slackening of the mobile complement, fixing S at its original coordinates. For this second version the strict inequalities between every original mobile label and every other label are hypotheses, as in the earlier written canonical-skeleton mobility theorem. The following is a necessary condition for a global optimizer; no triangle-free hypothesis is needed except for the rhombic interpretation.

Partition the unoriented unit edges into tracks by opposite-side continuation across rhombic faces, treating unit edges not incident with a rhombus as singleton tracks. One may instead group all edges of a common unoriented line into one label, or group lines with common phase modulo pi/3. Let lambda_e be an angular velocity variable common to edges with the same label. Fix J the 90-degree counterclockwise rotation, and for an oriented original edge e=(p,q) put
    u_e=q-p, w_e=lambda_e J u_e.
The sign reverses when the edge reverses. If every bounded nonrhombic face F satisfies the two scalar linear equations
    A_F(lambda)=sum_(e in boundary walk F) lambda_e J u_e = 0,
then every oriented closed walk has zero w-sum: on rhombi opposite unit vectors cancel with equal angular velocity, and all closed walks are combinations of bounded face walks and backtracks. Thus w integrates to vertex velocities x_p, unique up to common translation, by path integration from a fixed root. This is exactly LINEAR closure, not finite rotated-vector closure.

For any original diameter pair (p,q), define the linear functional
    B_pq(lambda)=(q-p) dot sum_(e in any fixed path p->q) lambda_e J u_e.
If A_F(lambda)=0 for all defect faces, this is independent of the selected path and equals (q-p) dot (x_q-x_p).

If there exists lambda with all A_F(lambda)=0 and B_pq(lambda)<0 for EVERY active diameter chord, the original configuration cannot be a global optimizer. Indeed set p(t)=p+t x_p, a straight vertex translation. On each original unit edge the squared distance is
    |u_e+t lambda_e J u_e|^2 = 1+t^2 lambda_e^2 >= 1.
On every original diameter pair the squared distance is
    D^2 + 2t B_pq(lambda)+t^2|x_q-x_p|^2 < D^2
for all sufficiently small positive t. The finitely many original nonunit and nondiameter pairs have strict slack, so a common sufficiently small t preserves separation and makes all distances <D. In the mobile-complement version leave all slackened mobile sites fixed and take t small enough for the same strict slack argument. The resulting one-separated n-point competitor has strictly smaller diameter; if necessary normalize its attained minimum distance downward to one. This is an actual global comparison. No finite-angle realization, equality of every contact length, or local-to-global assumption is used.

Moreover, for a near rhombus with short diagonal joining endpoints a,b, let its acute directed side gap be theta in (pi/3,pi/2), and let velocities of the two side labels be lambda_1,lambda_2 ordered along that gap. With u,v the unit side vectors whose gap is theta, the diagonal is v-u and its squared distance derivative under the integrated straight displacement is
    2 (v-u) dot (lambda_2 Jv - lambda_1 Ju)
      = 2 sin(theta) (lambda_2-lambda_1).
Hence the near-angle inequalities lambda_2<lambda_1 from the common phase cut indeed yield strict decreases of these actual near diagonals whenever LINEAR face closure holds. The diagonal remains >1 for small positive t by its original strict slack. If all unit edges and all diameter signs are handled, such a motion is already an improvement before any near diagonal reaches equality.

## 2. Exact dual obstruction and a phase-group compression

Write A for the real matrix of the two coordinates of all nonrhombic bounded-face closure equations, and B for the matrix of the active diameter functionals in fixed path coordinates. If the original configuration is globally optimal, the strict alternative in section 1 is impossible. Therefore there is a nonzero vector of nonnegative diameter weights mu and a vector z of real face multipliers satisfying
    B^T mu = A^T z.
One may normalize sum mu=1. Proof: let V=ker A. The linear subspace B(V) in the finite-dimensional diameter-coordinate space is disjoint from the open strictly negative orthant. Separating the subspace from that cone gives a nonzero functional mu annihilating B(V), nonnegative on the positive orthant (choose sign accordingly). Then B^T mu lies in V^perp=range(A^T). This argument does not require any stress to be strictly positive on every diameter edge. It applies also with dependent face equations and singleton track labels.

The common phase cut of NEAR-RHOMBUS-ANGULAR-CUT.md supplies an explicit vector lambda(c) on phase groups (phase modulo alpha=pi/3). Modulo a common rotation, this family spans ALL angular velocity vectors constant on phase groups. To see this, as c traverses the phase circle lambda(c)=-((theta-c) mod alpha) changes at unit slope for every group until c passes a group phase, when that group's value jumps by -alpha (the direction of the jump depends on the convention of increasing c; here it is -alpha). Take the two one-sided limits across a single group phase. Their difference is exactly -alpha times the coordinate indicator of that group, while all other coordinates are continuous. Hence all group indicators lie in the linear span of these vectors, using closure of a finite-dimensional subspace. The common constant vector represents a rigid first-order rotation: it is killed by A and B, since the original face displacements sum to zero and a diameter vector is perpendicular to its J-rotation.

For the phase-group version one can therefore test only the finitely many phase-group indicator columns. If there are g distinct phase groups and f nonrhombic bounded faces, the space of linearly integrable angular velocities has dimension at least g-2f, including the common rotation. In particular when g>2f+1 there is a nonrotation infinitesimal unit-preserving motion in the following precise sense: if all edge angular velocities are not the same, it cannot be a single rigid translation/rotation on a connected noncollinear graph, since each edge relative velocity determines its angular velocity. This is NOT a diameter-shortening theorem; the actual diameter signs must still be checked, or the dual certificate excluded.

## 3. Exact unresolved obligation

For the original matching supported in near rhombi, a phase cut loses fewer than 10/D of the angular inequalities; its remaining angles are simultaneously compressible as scalar variables. The missing step has now been reduced from nonlinear vector closure to linear algebra plus strict active-diameter signs. The actual original geometry may have many nonrhombic faces or many diameter chords; the dual identity may hold. No unconditional exclusion of the dual, no verified full original geometry, no new optimizer identified with the original one, and no exact triangle are claimed. The next concrete task is to use the planar track intersection bound and near-diagonal phase structure to rule out the dual identity for actual original diameter terminals, or combine a feasible partial shortening with hereditary deletion. The exact Erdős 99 target remains open.
