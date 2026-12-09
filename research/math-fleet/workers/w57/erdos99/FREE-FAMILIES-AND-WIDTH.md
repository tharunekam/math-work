# Diameter-minimizing point sets and independent motion

These three deductions are written proofs. The unrestricted conclusion of Erdős 99 remains open.

## Large counterexamples have many independently variable sites

For all sufficiently large n, if some triangle-free global minimizer exists, then some triangle-free global minimizer at the same cardinality and diameter D has f > 19D + 1 labeled sites which can vary independently over open planar disks. All the resulting configurations remain triangle-free global minimizers. Their congruence classes have at least 2f independent real parameters.

Choose a triangle-free contact-minimal optimizer. The existence of this choice and the eventual lower bound on the number f of its sites with no unit neighbor are established in the FP19 development. [Pinned FP19 account, Theorem 2.8.2(iii)](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/writeup/erdos99.md)

There is a direct way to release all these sites simultaneously even if one is initially an endpoint of a diameter. Let o be the centroid of the finite configuration. For every point p in it, the triangle inequality gives distance from p to o at most (n−1)D/n, strictly below D. Move all f free sites by the same homothety about o of ratio 1−ε and fix the other sites. When ε is sufficiently small, every pair with a free endpoint retains its strict lower slack above distance one. Its distance becomes strictly less than D, by convexity for a fixed and a moving point, and by exact scaling for two moving points. Every unit contact remains fixed. Global minimality then forces a fixed-fixed pair at distance D. All inequalities involving a moved site now have strict slack at both ends. Finite minimum slack supplies a common radius r > 0 so that displacing any combination of moved sites by less than r preserves those inequalities. Shrink r to make these open disks disjoint. This proves the asserted independent motion.

For a concrete parameterization modulo congruence, choose two distinct fixed anchors, for instance the endpoints of a unit contact. Within each motion disk choose a smaller disk on one side of the line of anchors. The pair of squared distances from a point in this disk to the anchors gives smooth local coordinates. After placing the anchors at (0,0) and (a,0), subtracting the squared distances gives 2ax−a², and the sign of y fixes y from the first squared distance. This gives an open set of 2f independently variable entries in the labeled squared-distance matrix. Forgetting the labels identifies finitely many matrices, preserving semialgebraic dimension. Equivalently, each unordered congruence class has only finitely many representatives in the parameter family, since the preimages of the two anchors determine a plane isometry up to a choice of reflection and the disjoint disks determine the labels of the moved sites.

In particular, if the moduli of all n-point optimal configurations have dimension o(√n), the Erdős 99 conclusion follows. Indeed the separated-set cardinality bound n ≤ κ(D+2)², with κ = π/(2√3), gives D ≥ √(n/κ)−2. Conversely, the dimension of the subspace of *triangle-free* optimal configurations, assigning the empty set dimension −1, must eventually be o(√n) if the Erdős 99 conclusion holds. Thus the subspace criterion is equivalent to the original problem. A bound for the moduli of all optimizers is a stronger sufficient condition.

## Curvature strengthens the count of diameter pairs

In the dominated, contact-minimal-within-its-labels optimizer used in the w57 chord count, let S be the connected unit skeleton, K its convex hull, t its number of unordered diameter pairs, and D its diameter. The written exterior boundary proof gives 2t ≥ L ≥ perimeter(K), where L is the length of the exterior boundary walk, with bridges counted twice. Indeed, if S has s vertices and m unit edges, then 2s ≤ m+t+2 by the checked hereditary row theorem. Euler's formula and the absence of triangular faces give m ≤ 2s−2−L/2. The exterior walk visits all hull vertices and its Euclidean length dominates the hull perimeter. Each diameter pair of S pulls back to a distinct diameter pair of the original connected core. [w57 chord count and provenance](https://github.com/tharunekam/math-work/blob/289d67d612e8123d1172843e46673abe826fc9b3/research/math-fleet/workers/w57/erdos99/DIAMETER-COUNT.md)

Let Z be the 2t oriented diameter vectors of S. They lie on the circle of radius D, form antipodal pairs, and have pairwise distance at least one by the checked endpoint inequality. The polygon conv(Z) is contained in K−K. Perimeter is monotone under convex inclusion and additive for planar Minkowski sums, so perimeter(conv(Z)) ≤ 2 perimeter(K). In half a revolution there are t angular gaps, summing to π and each at least δ = 2 arcsin(1/(2D)). The full round repeats those gaps. For D > 1 we have t ≥ 2. Concavity of sine on [0,π/2] implies that the minimum sum of the t chord lengths is achieved when t−1 gaps equal δ and the remaining gap equals π−(t−1)δ. To see this, translate the lower bounds to zero. The resulting domain is a simplex, and concavity bounds the value from below by the common value at its vertices.

Consequently

$$
2t \geq \operatorname{perim}(K)
\geq t-1+2D\cos((t-1)\arcsin(1/(2D))).
$$

For an unbounded sequence of triangle-free minimizers, this yields liminf t/D ≥ 1.4781702…, the unique root of x = 2 cos(x/2) in [0,π]. In detail, t/D is bounded by π since tδ ≤ π and δ ≥ 1/D. At a convergent subsequence, D arcsin(1/(2D)) tends to 1/2. The resulting constraint x ≥ 2 cos(x/2) gives the claim. The same lower bound therefore holds for the count of original internal diameter pairs divided by D.

## The width of every optimizer is within a cube-root error of its diameter

Let A be any n-point global minimizer, D its diameter, K its convex hull, and W its width in an arbitrary direction. Then

$$
(D-W)^3 \leq \frac{27\pi^2}{64}D.
$$

The lattice-translation competitor gives n ≥ πD²/(2√3)+1. The planar Groemer–Oler inequality gives n ≤ 2 area(K)/√3 + perimeter(K)/2 + 1. The perimeter bound perimeter(K) ≤ πD therefore gives πD²/4−area(K) ≤ √3πD/4. [Lattice competitor and normalization](https://github.com/tharunekam/math-work/blob/289d67d612e8123d1172843e46673abe826fc9b3/research/math-fleet/workers/w57/erdos99/lean/W57LatticeMean.lean) · [Groemer–Oler and the previously stated square-root directional width estimate, Lemma 3.3](https://hexagonmath.org/pdf/2612.00324v1)

Write h = D−W. The difference body K−K is in the disk of radius D, and its projection in the selected direction lies in [−W,W]. Two opposite circular caps of depth h are missing. Each cap has area at least

$$
\int_0^h 2\sqrt{2Ds-s^2}\,ds \geq \int_0^h 2\sqrt{Ds}\,ds
=\tfrac43\sqrt D\,h^{3/2}.
$$

Brunn–Minkowski gives area(K−K) ≥ 4 area(K). Dividing the area deficit of the difference body by four and applying the preceding upper bound yields the stated cubic inequality. This is a restriction on the full optimizer. Its unit-contact skeleton may occupy a smaller region.
