# Strict full-lattice Hall surplus and exterior vacancy routing

2026-12-12 UTC. Independent written research handoff for w57 generation 5,
run w57-erdos99-20261205. Based on the diameter-line handoff
04af8778e4100b59c4917a01431f69e58b1c7183. Not Lean verified.

## 1. Full-lattice strict Hall theorem

Let L be ANY translated and rotated unit triangular lattice in the plane.
For a finite one-separated set S define N(S)={l in L: dist(l,S)<1},
where N(empty)=empty. Then

    |N(S)| >= |S|, with equality iff S is a subset of L.       (1)

Proof: remove N(S) from L and insert S. This is a one-separated packing.
All changes are bounded. Choose an integer m large enough that copies of
the changed region under the period lattice m(L-L) have pairwise distance
greater than 1. The period lattice can also be chosen large enough that
two neighboring unchanged sites of L remain. Periodize the replacement:
there are m^2+|S|-|N(S)| sites per period of area m^2 sqrt(3)/2.
The planar equal-circle packing bound gives |S|<=|N(S)|.

For equality we justify the requisite periodic rigidity, rather than
assuming uniqueness of a general infinite density maximizer. A periodic
packing attaining the triangular density is saturated: if any point is
at distance >=1 from every center, inserting its orbit under a sufficiently
large multiple of the period lattice increases density, a contradiction.
The distance to the packing on the compact period torus therefore has
maximum strictly less than 1. Take a periodic Delaunay triangulation
(triangulate cocircular faces periodically). Every triangle has sides
>=1 and circumradius R<1. By the sine law every angle is strictly
greater than pi/6. The largest angle gamma belongs to [pi/3,2pi/3),
so its sine is >=sqrt(3)/2. The two adjacent sides are >=1; area is
therefore >=sqrt(3)/4. Equality requires gamma=pi/3 and both adjacent
sides 1, hence an equilateral unit triangle. The torus triangulation
has twice as many faces as vertices by Euler and edge-face incidence.
At maximum density the average triangle area is exactly sqrt(3)/4.
All faces are consequently equilateral unit triangles. Propagation
across their edges gives a single unit triangular lattice. The two
unchanged neighboring sites fix that lattice to be L: a unit vector
between them and the 60-degree rotation of that vector generate L.
Thus all inserted sites belong to L. The converse is immediate since
distinct lattice sites have distance >=1 and each site conflicts with
itself only. This proof uses the classical density upper bound (Thue)
and standard periodic Delaunay triangulation, not uniqueness of arbitrary
nonperiodic density maximizers. Alternatively the triangle argument
proves the periodic density bound after saturating the torus packing.

Consequences by finite Hall matching (all relevant neighbors finite):
every finite one-separated S admits an injective labeling by sites of
L at distance STRICTLY below 1, for every lattice phase and rotation.
If S is disjoint from L, the injection exists even after forbidding ANY
one lattice site, since every nonempty subset has at least one surplus
neighbor. Coincident sites of S and L are isolated conflict pairs, so
the strict result applies independently to the remaining sites.

## 2. Sharper phase-average interior labels, no optimality needed

Let A be any finite planar one-separated configuration, K=conv A
with nonempty interior, D its diameter and P its perimeter. Let
Q=L intersect int K and let M be a maximum matching to Q.
Define the exterior collar
    C=(K+open unit disk) minus int K.
Restrict a full-lattice injection from (1) to Q. Every removed label is
in C, and no two original sites used the same removed label. Therefore

    |A|-|M| <= |L intersect C|.                              (2)

Moreover there exists a maximum matching to Q in which EVERY original
site of distance >=1 from the boundary of K is matched. Such sites have
all their strict conflict neighbors inside int K; restrict the full
injection and extend to maximum cardinality by augmenting paths, which
do not unmatch already matched original vertices.

Averaging (2) over a uniform lattice phase, at ANY fixed rotation,
and using the planar Steiner formula for the outer parallel body,

    E(|A|-|M|) <= (P+pi)/(sqrt(3)/2)
                <= (2pi/sqrt(3))(D+1).                      (3)

Boundary curves have area zero, so the open/closed collar convention
does not affect this expectation. The classical convex perimeter
bound P<=pi D applies. For D>=160 the last bound is <3.7D,
improving the previous 5.5D optimizer-only bound, even without
optimality. E.g. use pi<22/7, sqrt(3)>173/100 and D+1<=161D/160.
There is a single phase with fewer than 3.7D unmatched originals.
For that phase a maximum matching can be chosen to cover every deep
original as above. Hence all but fewer than 3.7D of any disjoint
matching of original near-unit edges have two distinct labels in
one unit triangular lattice. The labels still have displacement
<1, not small displacement or exact original distances.

## 3. Strict exterior Hall transport

Fix a generic phase L avoiding A (only finitely many phases excluded
modulo a cell). Let B be the finite conflict graph from A to Q, M a
maximum matching, U its unmatched original vertices, P_M the directed
collapsed transport graph of ALTERNATING-TERMINAL-SEPARATORS.md.
For any nonempty subset V of U let R(V) be all originals reachable
from V. All Q-neighbors of R(V) are matched, or there would be an
augmenting path; their matches lie in R(V). No arc enters a source,
so R(V) contains exactly V as unmatched originals. Thus
|N_Q(R(V))|=|R(V)|-|V|. By strict (1),

    |N_{L minus Q}(R(V))| >= |V|+1.                          (4)

In particular every unmatched source has at least TWO exterior
lattice neighbors reachable through its alternating component.
Furthermore for ANY single forbidden exterior lattice site e there
are |U| mutually vertex-disjoint alternating augmenting paths from
the unmatched originals to distinct exterior lattice sites other
than e, with all intermediate candidate vertices in Q.
Indeed (1) supplies a full injection into L minus {e}; compare it
with M in their symmetric difference. Each M-unmatched original
begins an alternating path ending at an M-unmatched candidate.
A path ending in Q would augment M within Q, impossible. Thus
all paths end in exterior candidates; components are disjoint.
Truncate to the finite neighbor set of A. If U is empty this is
vacuous. This statement also holds after removing isolated
coincident pairs if the phase is nongeneric and e is not one of
those coincident sites.

Combine with actual global optimality: let s=|A|-|Q|, Delta=|Q|-|M|.
Previous exact separator/cover-rank theorem implies for every
original diameter vertex cover H that at least Delta+1 disjoint
directed paths run from U to H, and a maximum matching exists
with all but at most s-1 of its unmatched originals in H.
Equivalently EVERY diameter-free W can be matched except at
most s-1 originals, since for X subset W the mixed packing
X union (Q minus N_Q(X)) has diameter strictly below D, and
therefore |X|-|N_Q(X)|<=s-1. Hall with s-1 extra dummy candidates
then gives the stated matching, extendible to a maximum matching.
For s=1 this gives a maximum matching saturating any specified
diameter-free W and simultaneously all deep originals when
W includes the deep originals. The two path families (to a cover,
and to exterior labels) need NOT be jointly disjoint; no such
claim is made.

## 4. Scope and open obligation

The full-lattice Hall theorem and bound (3) use density and rigidity
rather than original optimality. They do not rule out the coherent
small-dilation countermodel. The genuine global optimizer condition
in section 3 forces a boundary-connected transport system from the
same unmatched sources that must reach original diameter terminals.
A next step is to exploit these two routing requirements together
with original boundary geometry or a small displacement field.
The >n/19 nonunit matching and unrestricted exact original triangle
remain unresolved. No Lean kernel result or official solution claim.
