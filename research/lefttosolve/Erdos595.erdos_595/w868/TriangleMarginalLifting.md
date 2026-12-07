# Prescribed marginals and pair-kernel obstructions for triangle witnesses

December 7, 2026. Written ZFC supporting results, not a solution of Erdős 595
and not yet kernel-checked. This extends TriangleSplitting.lean and
RegressiveKernels.lean, without changing their hypotheses or files.

Let G be a simple graph on a linearly ordered set X, E its unordered edges
(represented by increasing pairs), and T its increasing triangles (x,y,z).
Write e01,e02,e12:T→E for the three projections. A triangle witness is an
ordinary ultrafilter U on T containing, for all p,q:X×X→ℕ, the set

    p(x,y)=p(x,z),   q(z,x)=q(z,y).

This is exactly the condition in TriangleSplitting.lean. Equivalently U
contains the monochromatic-triangle set for every c:E→ℕ. In one direction
take p and q to be the symmetric extension of c. In the other direction
colour the increasing edge a<b by the ordered pair (p(a,b),q(b,a)), encoded
in ℕ. Equal colours on all three edges imply both specified agreements.

## 1. Exact image of the triangle witness space

Let J be the ideal of subsets B⊆E for which (X,B) has a countable
triangle-free edge cover. Let I be the ideal of A⊆X for which G[A] has
such a cover. These are hereditary and closed under countable unions:
for J use the union of the palettes; for I, disjointify the sets, use
their individual palettes with a common indexing by ℕ, and cover edges
between distinct pieces by countably many cuts (or by the first differing
bit of the piece indices). The same vertex-union argument works for a
family indexed by at most the continuum, using distinct binary codes.

The exact possible common edge marginals of triangle witnesses are the
ultrafilters V on E disjoint from J. Moreover all three edge marginals
of every such witness coincide, and the exact possible common vertex
marginals are the ultrafilters P on X disjoint from I.

Proof. For any B⊆E use its indicator as an edge test. U concentrates on
triangles with either all edges in B or all outside B, so the three
pushforwards agree on membership of B. Write their common value V. If
B∈V∩J, choose a countable safe colouring on B and extend it to E with
an extra colour outside B. The U-large sets "all edges in B" and
"monochromatic for this colouring" have empty intersection. Contradiction.

Conversely, fix any V disjoint from J. Take all sets of the form

    {t∈T : e01(t),e02(t),e12(t)∈B and c is monochromatic on t},

where B∈V and c:E→ℕ. They have the finite intersection property:
intersect finitely many B's and encode the finitely many c's into one
natural number. The intersected B is not in J; hence its induced edge
colouring has a monochromatic triangle. Extend this family to an
ultrafilter U by the ultrafilter lemma. It passes every test and all
three edge images contain V, hence equal V. No countable completeness
is claimed or required.

For vertices, using p(a,b)=1_A(b) and q(b,a)=1_A(a) gives equality of all
three vertex images. Call that image P. If A∈P∩I the safe colouring of
G[A] extended to E contradicts the witness exactly as above.
Conversely, for P disjoint from I use all triangles with all three
vertices in A∈P, monochromatic for c:E→ℕ. Their finite intersection
property follows from A∉I. This proves the claimed image description.

In particular the induced map from J-avoiding edge ultrafilters to
I-avoiding vertex ultrafilters is surjective. To see that this map is
well-defined without choosing a lift, for any A⊆X the crossing edges
form a bipartite member of J. Thus an edge ultrafilter V avoiding J must
choose one of E(G[A]), E(G[X\\A]); its two endpoint pushforwards coincide.
This also identifies the vertex marginal of every lift of V uniquely.

A useful stronger simultaneous formulation: prescribed V and P have
a common lift iff for every B∈V and A∈P the restricted edge set
B∩E(G[A]) is not in J. The necessity uses a safe colouring of the
restriction; sufficiency is exactly the above finite-intersection
argument with both constraints included. This is a parametrization,
not a construction of the required proper ideal quotient.

## 2. No disintegration over a pair containing the maximum

Now X is well-ordered. Suppose a triangle witness were a mixture over
the long edge (x,z): there are an ultrafilter V on E and, for each
a<b, an ultrafilter K_ab on X such that membership of S⊆T in U is
equivalent to

    { (a,b)∈E : {m : a<m<b and (a,m,b)∈S}∈K_ab } ∈ V.

In particular, for V-many (a,b), the kernel concentrates on actual
middle vertices of triangles. For each fixed a define a binary function
p_a on X by well-founded recursion in b. Put

    p_a(b)=1 iff {m<b : p_a(m)=1} ∉ K_ab

for a<b with (a,b)∈E; put 0 at the other points. The kernel is already
fixed, so the right-hand side depends only on earlier values. For each
good base edge, K_ab contains {m:m<b} and is an ultrafilter; consequently
it concentrates on m with p_a(m) ≠ p_a(b). (If p_a(b)=0, the earlier
ones belong to K_ab; otherwise their complement within the earlier
segment belongs.) Define p(a,b)=p_a(b). The mixture therefore concentrates
on p(x,y)≠p(x,z), contrary to the left endpoint test.

Exactly the same reasoning excludes a mixture over the upper edge
(y,z), with a kernel for x<y: for each fixed z recurse in y and define
q(z,y) opposite the kernel majority on earlier x. This contradicts
q(z,x)=q(z,y). No uniformity, completeness, or independence of the
kernels is needed. These are pair-conditioned extensions of the existing
regressive maximum-vertex obstruction. They do NOT exclude arbitrary
ultrafilters on triangles: disintegration is an additional hypothesis,
not an automatic property of ultrafilters.

## 3. Countable reservoir obstruction for a lower-edge mixture

Assume G is K4-free. For any ultrafilter Q on X put

    S(Q) = {v : N_G(v)∈Q}.

G[S(Q)] is triangle-free: three pairwise adjacent vertices in S(Q)
have a common neighbour by finite intersection in Q, yielding a K4.
That neighbour is distinct from all three because G has no loops.

Suppose U is a triangle witness disintegrating over the lower edge
(x,y), with kernels K_xy on the possible third vertices z>y, in the
same membership sense as above. For V-many base edges, K_xy contains
N(x)∩N(y), so x,y∈S(K_xy).

If for each x there is a countable family (Q_x,n) of reservoirs such
that for V-many base edges (x,y) at least one n satisfies
x,y∈S(Q_x,n), then this mixture is impossible. This condition in
particular holds if K_xy is one of countably many ultrafilters indexed
by x on V-many base edges, but is weaker than kernel identity.

Indeed define p(x,v)=0 when no such n exists, and otherwise
p(x,v)=1+the least n with x,v∈S(Q_x,n). On a U-large set the lower
edge has positive p(x,y). Equality p(x,y)=p(x,z) would place all
three triangle vertices in the same triangle-free S(Q_x,n), impossible.
This contradicts the left endpoint test. The proof only uses the
lower-edge marginal and the countable reservoir property, so the
obstruction is valid even without an actual mixture. Dually, at the
maximum endpoint the analogous countable reservoir test rules out
U-large upper edges covered by its endpoint-indexed reservoirs.

Thus any candidate built by pair-conditioned kernels over a well-order
must use the lower edge and must evade every countable reservoir family
at its lower endpoint on a marginal-large set. Arbitrary correlated
triangle witnesses need not admit any such kernel. Neither this
obstruction nor the lifting theorem supplies a ZFC K4-free witness.
