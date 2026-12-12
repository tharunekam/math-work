# Phase-weighted exposed-area obstruction and exact lattice phase sweep

2026-12-12 UTC. Written mathematical results for the existing w57 owner, not Lean-checked. Root remains open. Inputs: PATCH-REPLACEMENT.md and the maximum-closure handoff at 92e5a25259de238fbd2cf00eefba8a94b81af885. These results use true global minimality, preserve cardinality, and yield a strictly smaller diameter whenever a certificate succeeds.

## 1. Phase-weighted necessary inequalities

Let A be an original globally diameter-minimizing one-separated n-point set, with n>=2 and D>0. Let K=conv A, H any vertex cover of its diameter graph, X=A minus H, and S any subset of X. Write M=|H|+|S|-1. Put
    U=int(K) minus union_{a in X minus S} B_open(a,1).
For the ordinary area test we have |U|<=c0 M, where c0=sqrt(3)/2. If K has empty interior, U is empty and the following count assertions are trivial.

Fix ANY rotation Lambda of the unit triangular lattice. Let P be a half-open fundamental parallelogram and let N(t)=#((Lambda+t) intersect U). For every t, N(t)<=M: otherwise the surviving old sites together with >=|H|+|S| lattice sites form a one-separated packing with at least n points. Every new point is strictly interior to K and hence has distance strictly less than D to every point of K. All retained original distances are strictly less than D because H covers the diameter graph. Taking n points and scaling down by their minimum distance (if it exceeds 1) contradicts original optimality. Coincidences with retained sites are excluded by the open-unit-disk condition.

Let w be ANY nonnegative measurable Lambda-periodic function with integral_P w=c0. Partitioning the plane by lattice translates of P and using Tonelli gives
    integral_U w(x) dx = integral_P w(t) N(t) dt <= c0 M.       (1)
This is not a change of packing density: it is a weighted average over translations of exactly the same one-separated lattice. The old area test is w=1.

For fixed H and fixed w, the maximum-closure/min-cut proof applies without alteration to the nonnegative atom weights
    a_B(w)=integral_{atom of exact conflict set B} w(x) dx.
A necessary inequality is
    max_{S subset X} [sum_{B subset S} a_B(w)-c0|S|] <= c0(|H|-1).
Thus one can optimize the spatial deletion set at every chosen phase weight. This is stronger than uniform averaging. Conversely, if for some S the strict refill inequality N(t)>M holds on a positive-measure set E of phases, w=c0*1_E/|E| violates (1). There are finitely many S, so the whole family of weighted-closure tests is equivalent to the absence of a positive-measure set of improving lattice phases for fixed H and rotation. Isolated boundary phases are NOT excluded by this equivalence; Section 4 handles them separately. No claim is made that triangular lattice insertions exhaust arbitrary competitors.

## 2. Explicit Fourier certificate and quantitative discrepancy margin

Let Lambda* be the dual lattice (xi dot lambda integer for every lambda in Lambda). Define
    C(xi)=integral_U exp(2*pi*i*xi dot x) dx.
For any finite list of DISTINCT frequencies xi_1,...,xi_p, the Hermitian matrix
    B_ab=C(xi_b-xi_a)
obeys
    B <= c0 M I   in positive semidefinite order.               (2)
Indeed take w=|sum_b z_b exp(2*pi*i*xi_b dot x)|^2/(sum_b |z_b|^2) for any nonzero coefficient vector z. Orthogonality on P normalizes w, and (1) is exactly z*Bz <= c0 M ||z||^2. Any rigorously certified Rayleigh quotient larger than c0 M supplies an actual strict-diameter refill. The diagonal-only test is the old area bound. In particular
    |C(xi)| <= c0 M-|U|   for nonzero xi in Lambda*.
Multiple frequencies can improve on the two-by-two test. A certified lower bound for the smallest eigenvalue of c0 M I-B, or a specific rational/algebraic trial vector with certified integrals, is preferable to unverified floating eigenvalues.

A separate discrepancy bound, with no Fourier expansion, is valid for every translation v:
    c0 M-|U| >= (1/2) integral_P |N(t+v)-N(t)| dt.             (3)
This follows pointwise from |N(t+v)-N(t)| <= (M-N(t+v))+(M-N(t)), followed by translation invariance. The right side can be evaluated using the same projected arrangement in Section 4.

For a nonempty positive-area U as above the area inequality is actually strict. Proof: U is a bounded Boolean combination of a convex polygon interior and finitely many disks. Its boundary contains a relatively open, regular straight or circular arc with U on just one side (take a boundary segment of a positive-area arrangement cell abutting the unbounded complement, or its union boundary). Choose a generic rotation of Lambda. Only finitely many nonzero lattice shifts of length at most diam(K) can relate two points of the boundary. Exclude the finitely many angles at which a nonzero such shift makes two of the supporting lines coincide or two supporting circles coincide. For lines with the same normal, the coincidence equation is a prescribed projection of a rotating nonzero vector, and has at most two angle solutions; for equal-radius circles the coincidence equation is equality of the rotated shift to a fixed center difference. Nonparallel lines and line/circle pairs cannot share an open arc. Hence the chosen arc meets every shifted boundary in at most finitely many points. Pick a point on it away from these intersections and all vertices; in a sufficiently small disk of phases exactly one lattice site crosses the boundary of U. Counts on the two open sides differ by one. Since N<=M everywhere, the lower-count side has positive area with N<=M-1. Integrating gives |U|<c0 M. Equivalently, a disk of radius rho wholly in the lower-count side and injective on the torus certifies the explicit margin c0 M-|U|>=pi rho^2. This is a geometry-dependent margin, not a uniform asymptotic one.

## 3. Exact finite example where the weighted test is strictly stronger

This is an actual finite one-separated configuration, NOT an optimizer or a counterexample to Erdős 99. Let A be the four corners of the rectangle [0,2] x [0,1]. Its minimum distance is exactly 1 and D=sqrt(5). Remove all four old points (choose a diameter cover H, S=A minus H). Then U=(0,2)x(0,1), M=3. The unweighted area test for this deletion set passes since 2<3sqrt(3)/2.

Orient the unit triangular lattice with horizontal unit rows, vertical spacing h=sqrt(3)/2. For almost every horizontal phase each row inside U has exactly two points. The normalized vertical phase has two rows on an interval of length a=1/h-1=2/sqrt(3)-1, and one row on its complement. Thus the phase count is 4 on that interval and 2 elsewhere, up to a measure-zero set of boundary phases. In particular there is an actual strictly smaller diameter 4-point competitor.

There is even an explicit certificate using only eight frequencies in (2). Center the normalized vertical phase t at the middle of its two-row interval and use the Fejer weight
    w(t)= (1/8)|sum_{j=0}^7 exp(2*pi*i*j*t)|^2.
It integrates to 1 over a normalized period. Outside |t|<a/2 its mass is at most
    (2/(8*pi))*cot(pi*a/2) <= 4/(8*pi^2*a) < 7/18,
using cot x<=1/x, pi^2>9, and a>1/7 (equivalent to 49>48). Thus weighted count is strictly greater than 2+2*(11/18)=29/9>3. This proves violation of the finite Fourier matrix inequality without floating point or numerical quadrature. The example separates the tests for the stated deletion set only; it does not assert that every other unweighted deletion set passes.

## 4. Exact phase-sweep oracle including boundary-only exchanges

Fix H and the lattice rotation, and suppose K is two-dimensional. The original replacement matching formula applies with Q(t)=(Lambda+t) intersect int K. Use the bipartite conflict graph between X and Q(t), with an edge for distance <1. Equal coordinates give a conflict edge too, so the two copies cannot both be selected. The largest one-separated mixed packing with strict diameter <D has exactly
    |X|+|Q(t)|-nu(t)
points among these vertices, where nu(t) is the maximum matching size. It contradicts optimality iff this number >=n. This follows by Konig's theorem as in PATCH-REPLACEMENT.md.

There is a finite exact phase arrangement in the CLOSED fundamental parallelogram Pbar. For each lattice vector lambda for which Pbar+lambda meets K, insert all clipped translates of hull sides (partial lines) and, for every a in X, the clipped circles |t+lambda-a|=1. Include the four sides of Pbar. The truth of strict hull membership and each strict distance conflict is constant on every relatively open stratum, including 1-dimensional arcs and 0-dimensional intersection/tangency points. Coincident supporting pieces are merged with all their labels retained. Therefore the entire labeled Q(t) and conflict graph are constant on each such stratum. Evaluate the maximum matching on one representative of EVERY nonempty stratum. Unlike weighted integration, this captures a refill existing only at contact-equality phases. Including both copies of a fundamental edge merely repeats a translation and is harmless.

The number of relevant clipped pieces is O(n+D), with an absolute constant for the unit triangular lattice. For each old site a, lattice shifts whose unit circle can meet Pbar lie in a constant-radius disk about a; there are O(1) of these by disjoint radius-1/2 lattice disks. For a hull side of length L the relevant shifts lie in the side minus Pbar, a bounded-width neighborhood of a segment. Disjoint radius-1/2 disks about these shifts lie in a bounded-width tube of area O(L+1), so there are O(L+1) shifts. The hull perimeter is <=pi D by the planar perimeter-diameter inequality, and consecutive hull vertices are at least one apart, so their count is <= perimeter. The total side count with multiplicity is O(D). The clipped pieces have constant algebraic degree; distinct supporting lines/circles intersect at most twice, and endpoints, coincident pieces and tangencies can be handled by subdivision. Hence O((n+D)^2) strata suffice. Also |Q(t)|=O((D+1)^2) by disjoint disks. For algebraic input coordinates and algebraic rotation, the arrangement and sign tests admit exact algebraic arithmetic; no claim is made of a bit complexity bound. In a geometric real-number model this yields a polynomial number of finite matching tests for a fixed H and rotation.

One can also certify absence of phase refills uniformly over all rotations for fixed algebraic A,H by real quantifier elimination: parameterize rotation by (u,v) with u^2+v^2=1 and phase by coordinates in [0,1]^2 in the rotated lattice basis. Translate the coordinate origin to a point of A so K lies in the radius-D disk. Only a finite uniformly bounded set of lattice indices can then lie in K. For each choice of retained old points and inserted indices the hull and distance conditions are polynomial inequalities in these four parameters with algebraic coefficients. A finite disjunction over choices is decidable. This is a completeness observation, not an efficient algorithm and not an assertion that such a refill always exists.

## 5. Scope and next obligation

This extends the fixed-cover exposure closure to genuine phase-dependent lattice matching certificates, with quantitative Fourier/translation discrepancy margins and an exact finite phase search. The strict area result is nonuniform and the four-point example does not scale to a large optimal counterexample. No proof presently forces a violating phase or a large enough margin in a hypothetical large triangle-free optimizer. In particular the positive-density nonunit matching is not yet excluded; the universal original-coordinate unit triangle statement remains open. No new Lean kernel acceptance is claimed.
