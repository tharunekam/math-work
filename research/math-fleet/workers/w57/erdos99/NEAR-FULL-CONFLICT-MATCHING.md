# Near-full interior packings must admit an almost complete conflict matching

2026-12-12 UTC, w57 generation 5. Written mathematical corollary of
ALTERNATING-TERMINAL-SEPARATORS.md (joint rank/transport theorem).
No Lean claim for the full geometry or matching theorem.

## 1. Uniform bound for arbitrary interior candidate

Use the notation of the companion note. A is an ORIGINAL globally
diameter-optimal one-separated n-point set, D>0, K=conv A, Q is any
one-separated subset of int K, q=|Q|, s=n-q>=1, nu is the conflict
matching number, Delta=q-nu, and U is the set of unmatched original
vertices for any maximum matching. Thus |U|=s+Delta and |A\U|=nu.
An arc of the collapsed transport graph joins sites at distance <2,
enters a matched A vertex, and cannot enter an unmatched source.

Theorem:

    |U| <= 4(s-1) + 16(2+sqrt(2)) nu/D
        <= 4(s-1) + 56 nu/D.                               (1)

In particular Delta <= 3s-4+56nu/D. For q=n-O(D) and n=O(D^2)
this shows that EVERY maximum conflict matching misses only O(D)
original and candidate sites, independently of the shape and pattern
of Q. It is not an assertion that original points lie ON the
candidate lattice, or that an approximate nearest-neighbor assignment
preserves unit vectors.

Proof. The coordinate ranges of A are <=D, so put A in a square of
side D and subdivide the square into four squares of side D/2,
assigning shared boundaries to just one cell. For each cell C, let
c be its center and W=A intersect the OPEN disk B(c,D/2).
The diameter of W is strictly less than D. Hence H=A\W is a
vertex cover of the original diameter graph. Every u in C has
distance <=sqrt(2)D/4 to c and lies in W.

By the exact cover-rank condition and vertex-disjoint transport
theorem in the companion note, there exist at least Delta+1
vertex-disjoint directed paths from U to H. Since |U|=s+Delta,
at most s-1 unmatched originals are omitted from this path family.
Consequently at least max(0,|U intersect C|-(s-1)) paths start in C.
Each such path must go from radius <=sqrt(2)D/4 to radius >=D/2.
Its total geometric length is >=(2-sqrt(2))D/4. Because each arc
has length <2, it has at least (2-sqrt(2))D/8 arcs.
Every vertex after the source is matched, and all these vertices
are distinct over the vertex-disjoint path family. The total number
of arcs of those paths is therefore <=nu. (Any paths chosen from
outside C can be ignored.) This proves

    |U intersect C| <= s-1 + 8nu/((2-sqrt(2))D).

Summing the four inequalities gives (1), using
32/(2-sqrt(2))=16(2+sqrt(2))<56. The paths may differ from cell to
cell; the proof does not count them as globally disjoint.

## 2. Phase-averaged global coarse triangular-lattice labels

Use Oler's packing inequality, already invoked in the worker's
previous packing comparison notes: for a one-separated set in its
convex hull K,

    n <= area(K)/c0 + perimeter(K)/2 + 1,    c0=sqrt(3)/2.

We use the classical isodiametric and perimeter inequalities
area(K)<=pi D^2/4 and perimeter(K)<=pi D. These are external
geometric inputs to the written corollary, not newly formalized.

Fix ANY rotation of the unit triangular lattice and take a uniformly
translated phase in its fundamental parallelogram. For each phase t
let Q(t) be its points in int K. There are finitely many potential
labels over the phase cell, so all relevant integer counts are
measurable. The standard translation averaging identity gives

    E q(t) = area(K)/c0.

Global optimality gives q(t)<=n-1 for every phase (interior insertion
would otherwise itself give a strict-diameter competitor). Hence
s(t)>=1 and E(s(t)-1)<=perimeter(K)/2<=pi D/2.

Apply (1) with the upper bound nu<=n for each phase, then average:

    E |U(t)| <= 2 pi D + 56 n/D.                            (2)

Oler and the area/perimeter bounds give
n<=kappa D^2+pi D/2+1, where kappa=pi/(2sqrt(3)).
For D>=160, (2) is strictly below 60D. To check the constant,
use pi<22/7, sqrt(3)>12/7, hence kappa<11/12, and
28pi/D+56/D^2<=28*(22/7)/160+56/160^2 in the coefficient
of D. The resulting upper bound
44/7+56*(11/12)+88/160+56/160^2 is <60.

Thus for every fixed lattice rotation there is a phase admitting
an injective assignment of all but at most 60D original sites to
distinct lattice sites within distance STRICTLY below one. Moreover,
the fraction of phases where more than L D original sites cannot be
matched is <=60/L for any L>0, by Markov's inequality. The matching
is an existential correspondence; labels alone do not prove a
unit triangle in the original set.

## 3. Relation to the established arithmetic matching

If the original triangle-free optimizer has M>n/19 disjoint
nonunit edges of length <=1+8/D, at most 60D of those edges have
an unmatched endpoint for the phase supplied above. Thus at least
M-60D of the original matching edges receive TWO distinct global
triangular lattice labels in a single orientation and phase.

For such an original edge ab with labels p,q, the triangle inequality
gives |p-q|<3+8/D<=3.05 for D>=160. The squared distance of distinct
unit triangular-lattice labels is the integer u^2+uv+v^2, so it is
one of 1,3,4,7,9. (To enumerate: (u+v/2)^2+3v^2/4<10
implies |v|<=3 and |u|<=3; the listed values are the positive
norms below 10.) This finite label alphabet does NOT transfer
rationality of squared distances to the original edges: the
correspondence permits displacement errors <1. In particular
the earlier denominator exclusion remains an independent
condition on original distances.

The global coarse bijection and the small separator criterion
are concrete starting points for trying to align existing
mesoscopic near-unit charts across seams. A further quantitative
or exact rigidity argument must control the label displacement
field, or find a separator of size <=Delta for some actual phase.
Neither (1) nor (2) alone rules out tiny coherent dilations, the
positive-density nonunit matching, or the unrestricted root.
