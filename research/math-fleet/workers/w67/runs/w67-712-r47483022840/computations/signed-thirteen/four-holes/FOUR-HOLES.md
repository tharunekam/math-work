# Four holes cannot attain signed score 161 on thirteen vertices

Write F=E−H for the ordinary-triple count minus the nonfork-hole count.
Assume F=161 and H=4 on thirteen vertices. The established twelve-vertex
bound F≤124 gives signed degrees r_i=37+s_i, where the nonnegative
integers s_i sum to two. The twelve-vertex bound E−2H≤122 further gives
h_i≤2+s_i, where h_i is the hole degree.

There is either one exceptional vertex with s=2, or two exceptional
vertices with s=1. Every regular vertex therefore lies on at most two
holes. An incidence type records the subset of the four hole names
containing each vertex. The holes are distinct triples.

## Complete incidence and integer-codegree reduction

Enumerate the incidence masks of the exceptional vertices. Fill the
remaining hole degrees with regular masks of size two and then size one,
and add hole-isolated vertices until there are thirteen points. Each hole
has total degree three. Quotient by permutations of the four hole names
and by permutations of vertices with the same deficit.

The Python implementation first reduces the exceptional masks by hole
permutations. The independent C++ implementation enumerates all labeled
exceptional masks and obtains 7,585 valid hole-labeled incidence multisets.
Both produce exactly 487 canonical classes, and their entire ordered
class lists agree byte for byte. Their common roster has SHA256
`401ca60c62621376fce7130d1c3b0d694be39fcb92658d6600c8f5a090c86cc0`.

For a pair i,j let k_ij be its hole codegree and q_ij its ordinary
codegree minus k_ij. The exact identities and elementary bounds are

\[
\sum_{j\ne i}q_{ij}=74+2s_i,
\qquad -k_{ij}\le q_{ij}\le11-2k_{ij}.
\]

The prior small-order ordinary caps used by the computation are

| Order | Caps indexed by the number of holes |
| --- | --- |
| 9 | min(54,48+2H) |
| 10 | 67,69,70,72,74 for H=0,1,2,3,4 |
| 11 | 92,94,95,96,98 for H=0,1,2,3,4 |

The two-point deletion identity bounds each q_ij using the eleven-point
cap. For a removed triple T, the identity

\[
F(V\setminus T)=50-\sum_{i\in T}s_i+
\sum_{\{i,j\}\subseteq T}q_{ij}-x_T
\]

gives an upper bound on its three q values. The signed value x_T is at
most one, and equals minus one when T is a designated hole.

For a removed four-set T, use

\[
F(V\setminus T)=13-\sum_{i\in T}s_i+
\sum_{\{i,j\}\subseteq T}q_{ij}-F(T).
\]

If T contains h holes, then F(T)≤min(3,4−2h). This follows from ordinary
tetrahedron-freeness and the disjoint ordinary/fork/hole alternatives.

The checker propagates integer lower and upper bounds through these sum
constraints. In a constraint L≤sum(q)≤U, it bounds each entry below by
L minus the other entries' upper bounds and above by U minus their lower
bounds. Every arithmetic operation is integral. The C++ implementation
derives the same inequalities directly from ordinary degrees and ordinary
pair codegrees, and runs the propagation in reverse constraint order.

Both implementations exclude 486 classes. The remaining class has four
disjoint holes, two exceptional vertices a,b on one hole, one hole-isolated
vertex, and the uniquely fixed pair codegrees

- q_ij=6 for regular pairs
- q_ai=q_bi=7 for regular i
- q_ab=−1

## The remaining class

The pair a,b has hole codegree one, hence ordinary codegree zero. Let X
be the nine vertices in the other three holes. For any distinct x,y in X,
deleting a,x,y leaves either one or two holes, and its signed score is
69−x_axy. At both hole counts the ten-point signed cap is 68. Therefore
every triple axy is ordinary. The same argument applies to bxy.

For each x in X, the triple abx is a fork. It is outside the four holes,
and the ordinary codegree of a,b is zero.

Choose the naming of a,b so that the arc b→a is absent. At most one vertex
of X receives an arc from a, because any two such vertices would form a
fork with a in its ordinary link. From each of the three holes contained
in X, choose a vertex receiving no arc from a. The fork on abx must then
have source x, so all three selected vertices send to a.

There are no arcs among the selected vertices. Any such arc, together
with the arc to a, would give a fork in one of the ordinary triples
through a. Their transversal is also outside the four holes. Thus the
four-set consisting of a and the three selected vertices contains no
hole and no fork, contrary to ordinary tetrahedron-freeness. This
excludes the final class and proves that H=4 cannot attain F=161.

## Independent checks and reproduction

The Boolean replay enumerates all 8,193 possible two-anchor incidence
choices on six outside points. The ordinary-link outgoing restriction
leaves 39 cases, and each admits the required incoming transversal.
The separate four-point enumeration checks all 729 partial orientations.
There is one orientation with all three arcs into the anchor and the
three required ordinary-link conditions. It has no fork. Relaxing the
link conditions yields 26 fork-covered positive controls.

`SignedThirteenFourHoles.lean` proves the ordinary-link selection,
incoming-pair implication, and incoming-quadruple contradiction without
axioms. Its arithmetic lemma uses the standard `propext` and `Quot.sound`
axioms. The incidence classification and integer propagation are verified
by the two native implementations in this packet.

Run `python verify-four-holes.py` from the unpacked packet directory to
regenerate both arithmetic reductions, compare the complete rosters,
and replay the Boolean checks.
