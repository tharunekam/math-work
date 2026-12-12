# Anchored exterior collar: a linear strain floor

2026-12-12. Bounded continuation of w57-erdos99-20261205, generation 5.
Based on handoff 314f8e7026f099b91534dba80b4762583391ac22.
Written mathematics, not Lean verified or independently reviewed.
Inputs: PERIODIC-EDGE-ENERGY.md, VANISHING-TERMINAL-ERRORS.md,
and the native original chord count 47478956837. This is a
necessary condition on the ORIGINAL triangle-free optimizer,
not a claim of an exact triangle in that optimizer.

## 1. Anchor lemma for arbitrary finite replacements

Let A be any finite one-separated planar set with convex hull K.
Let L be any translated/rotated unit triangular lattice and
g=|N(A)|-|A|, where N(A) contains exactly the lattice sites within
strict distance 1 of A. Periodize the replacement of N(A) by A
with a sufficiently large triangular sublattice period, then
saturate by adding h sites, as in PERIODIC-EDGE-ENERGY. Denote the
saturated periodic packing by P and its Delaunay triangulation by
T, with arbitrary periodic noncrossing triangulation of
cocircular cells. Take the period sufficiently large that the
entire 20-neighborhood of K embeds and is disjoint from the
20-neighborhoods of other copies of K. In this neighborhood all
edges have length <2. Every lattice site at distance >=1 from
K is retained. No new saturation point in this neighborhood can
be at distance >2 from K: its nearest L site is at distance
<=1/sqrt(3)<1, and that site has distance >1 from K, hence is
already retained.

For p an ORIGINAL hull-boundary site, let E_p denote the sum of
squared edge gaps |e|^2-1 over Delaunay edges with both endpoints
in the closed disk B(p,8), counted in the embedded planar copy.
We claim the uniform bound

    dist(p,L) <= 2305 E_p.                                  (1)

No global optimality, triangle-freeness or lower bound on the
size of the original packing is required in this lemma.

Proof. Choose an outward supporting unit normal n of K at p,
so n dot (x-p)<=0 for all x in K. Choose the lattice site lambda
nearest p+4n (distance <=1/sqrt(3)), and an elementary L triangle
T0 with one corner lambda. Each corner of T0 has projection
along n from p at least 4-1/sqrt(3)-1>2, and lies within distance
4+1/sqrt(3)+1<6 of p. Thus all three corners are retained
lattice sites. The triangle is a face of every chosen Delaunay
triangulation: each unit edge is a strict Gabriel edge, and no
other one-separated site lies within the closed unit
equilateral triangle apart from its corners (the barycentric
squared-distance identity bounds the weighted mean of squared
distances to the three corners by 1/3). The forced edges and the
absence of other vertices inside imply the face assertion.

Choose y in the interior of T0 so that the segment [y,p] meets
no vertex other than p and is not collinear with any edge.
This is possible by excluding finitely many lines in the open
triangle (all relevant edges/vertices are in the bounded
neighborhood). Traverse the distinct faces encountered until p.
Each is convex so cannot be visited twice; consecutive faces
share an edge. Each such face has diameter <2, so every vertex
of every encountered face is within distance <8 of p.
The final face has p as a corner. The union of the edge graphs
of these faces is connected and contains lambda and p.

If E_p>1/100, then dist(p,L)<=1/sqrt(3)<2305 E_p already.
Otherwise write s_F for the sum of the three squared gaps of a
traversed face. Then s_F<=E_p<=1/100. Each face angle differs
from pi/3 by at most 4 s_F, as follows directly by the cosine
law (the estimate is also in BULK-CRYSTALLIZATION). Explicitly
for squared adjacent sides a,b and opposite c in [1,1+s_F],
|cos(theta)-1/2|=|a+b-c-sqrt(ab)|/(2 sqrt(ab))<=s_F;
the arccos derivative is <2 on [0.49,0.51]. The weaker factor
4 suffices. Regard edge directions modulo pi/3. In T0 their
phase is exactly the L phase. Across each traversed face, the
difference of any two edge phases is <=4 s_F by its shared
vertex angle, including reversal of either edge. Inductively
each edge in the union has phase distance from the L phase at
most 4 sum_F s_F <=8 E_p (each edge belongs to at most two
distinct faces). This is <pi/6, so each oriented edge rounds
uniquely to one of the six unit L directions, with vector
error <=8 E_p + (|e|^2-1)/2. Indeed |e|-1<=gap/2, and the
chord length between two unit directions is at most their
smaller angular distance.

The ball B(p,8) has at most 289 sites of P by comparing the
disjoint open half-unit disks with the radius 8.5 disk. Take a
simple graph path from lambda to p in the face union; it has
at most 288 edges. The sum of its rounded vectors belongs to
the difference lattice L-L, so adding it to lambda gives an
actual L site. The error in its displacement from p is at
most 288*8 E_p + E_p/2 <=2305 E_p. This proves (1).
The phase transport is confined to a single face chain and
does not require a global chart, coherent grain labels, or
any displacement estimate in the bulk.

## 2. Collar energy bound and large-gap matching

Let T_A be the set of original diameter terminals, all uniquely
exposed hull vertices for D>0. For distinct points p,q with
|p-q|=D and x!=p, the inequality |x-q|<=D implies
(p-q) dot (x-p)<=-|x-p|^2/2<0. Any subset of T_A lies in
convex position. A disk of radius r>=1 contains at most
2*pi*r terminals: if it contains at least 3, the perimeter of
their convex polygon is at least their number by one-separation
and at most 2*pi*r by convex perimeter monotonicity; the
one/two cases satisfy the bound directly.

Let E_collar be the sum of the squared gaps of those periodic
Delaunay edges (embedded near K) with both endpoints within
distance 8 of boundary(K). Every edge counted by some E_p
for p in T_A belongs to this collar, and it can be counted by
at most 51 terminals (all in the radius-8 disk about one
endpoint, and 16*pi<51). Summing (1) gives

    sum_(p in T_A) dist(p,L) <= 117555 E_collar.              (2)

In addition, if b_epsilon terminals have dist(p,L)>epsilon,
choose greedily a subfamily of these terminals with mutual
distances strictly greater than 16. Each chosen terminal
removes at most 101 eligible terminals (32*pi<101) from
consideration, so its size is >= b_epsilon/101. Their closed
radius-8 balls are disjoint. Each contains an edge with
squared gap > epsilon/(2305*867), since by (1) its local
energy exceeds epsilon/2305, and it contains at most
3*289=867 edges of the induced simple planar graph (the
bound also holds with <=2 vertices). Choose one such edge per
ball. They form a vertex-disjoint family of Delaunay edges
in the collar. This conclusion allows saturation sites or
retained lattice sites as endpoints; it is NOT a matching
consisting solely of original sites.

## 3. Consequence for genuine original optimality

Suppose A is an original triangle-free global diameter
optimizer, D>=160. By the pinned native original chord count
47478956837, its original diameter graph has k>=D chords.
The written single-lattice terminal-error inequality of
VANISHING-TERMINAL-ERRORS states for epsilon<=1/16

    k <= 2 b_epsilon + 10600(D^(2/3)+D sqrt(epsilon)).

Use epsilon_*=(1/42400)^2, a fixed positive number. For
D>=(42400)^3 the last two error contributions are each
<=D/4, so b_(epsilon_*)>=D/4. The threshold and constants
are deliberately very loose. Combining with (1)-(2):

    E_collar >= epsilon_* D/(4*117555),
    g-h >= epsilon_* D/(4*117555*45*c0),
    number of disjoint collar Delaunay edges of gap
       >epsilon_* /(2305*867) is >= D/404,

where c0=sqrt(3)/2 and the second assertion uses the earlier
total edge energy bound E_total<=45 c0 (g-h).
All constants are independent of lattice phase, orientation,
period (provided it is sufficiently large), saturation order,
and cocircular diagonal choices.

In particular no such hypothetical triangle-free optimizer
can have a full-lattice conflict surplus g=o(D) for even one
phase, nor can its saturated replacement have g-h=o(D).
This is stronger than the strict Hall inequality g>=1,
and localizes a linear necessary defect to a fixed-width
boundary collar, even if the bulk is arbitrarily coherent.

The same argument gives a directly testable certificate for
ANY large optimizer: if some phase and saturated completion
has E_collar below the displayed threshold, then the original
configuration contains an exact unit triangle. This is a
conditional original-coordinate exact statement, not the
unrestricted root.

## 4. Limitations and next action

The proof of the terminal-error inequality and periodic energy
bound is ordinary mathematics in the cited durable notes,
not a new formal verification. No new Lean/native acceptance
is asserted here. The very large explicit D threshold is not
useful numerically. The previous phase-averaged upper bound
g<=pi(D+1)/c0-1 remains of order D and does NOT contradict
this lower bound. The collar defects may be entirely auxiliary
or coexist with the established positive-density nonunit
original matching. Neither exact equality nor a strict
shortening competitor has been established unconditionally.

Next: optimize or separate the collar contribution using
actual diameter-cover deletion costs and the preserved
exterior lattice; seek an exchange that spends less than
this unavoidable boundary defect. In particular an o(D)
residual-deficit construction would now suffice, without
needing a uniform bulk lattice phase. The unrestricted
Erdos99.erdos_99 remains open.
