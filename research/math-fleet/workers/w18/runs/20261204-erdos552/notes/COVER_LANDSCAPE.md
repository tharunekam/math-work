# General matching covers: existence landscape and exact compatibility gap

Date: 2026-12-04. Lane: w18. No root theorem is proved here. The verified
Extension and AllOrders Lean sources are frozen; this is research prose.

## 1. The exact sufficient class remains broader than the standard families

The target is a C4-free q-fold graph cover of K_q: q independent fibers of
q vertices, with a perfect matching between any two fibers. Triangles,
irregular codegrees, and lack of transitivity are allowed. Its order is q²
and its degree is q−1. `COVER_ROUTE.md` proves that existence on an eventually
bounded-gap set of integer parameters suffices for the full negation of
Erdős552(ii). A maximum forward gap B gives the explicit all-order bound
δ≥floor(√N)−B−2.

This review found no theorem establishing covers of this general class on
such a bounded-gap set, and no theorem excluding them. This is a report of
the literature checked, not an assertion that no relevant theorem exists.
Finite-field examples and individual non-prime-power examples do not
establish the needed existence statement.

## 2. Hoffman–Singleton: verification in the original paper

The original Hoffman–Singleton paper, *On Moore Graphs with Diameters 2
and 3*, IBM Journal of Research and Development 4 (1960), 497–504,
[DOI 10.1147/rd.45.0497](https://doi.org/10.1147/rd.45.0497), supplies the
required block construction directly. Section5, Theorems2 and3, identifies
the adjacency matrix on vertices at distance two from a fixed vertex as
having zero diagonal blocks and permutation off-diagonal blocks. Figure3
prints the 42-vertex matrix for the degree-seven graph.

A public copy of the original article is available
[here](https://www.mathpuzzle.com/MAA/29-HoffmanSingleton/Venn%20Diagrams/ibmrd0405H.pdf).
For degree seven the fibers number seven and have six vertices each.
Deleting one fiber therefore yields the required q=6 example. The original
spectral restriction on diameter-two Moore graphs is d∈{2,3,7,57}.

The cover deduction can also be checked directly. If the distinguished
vertex is v and its neighbors are u₁,…,u₇, take
Fᵢ=N(uᵢ)\{v}. Girth five makes the seven Fᵢ disjoint and independent.
A vertex x∈Fᵢ has uᵢ as its only neighbor in N(v). Its remaining six
neighbors lie in the other fibers, with at most one in each: two neighbors
in Fⱼ would make a four-cycle through uⱼ. There are exactly six other
fibers, so all those matching incidences are present.

## 3. Why distance-regular cover results do not settle the target

Godsil's *Covers of Complete Graphs*, Advanced Studies in Pure Mathematics
24 (1996), 137–163,
[DOI 10.2969/aspm/02410137](https://doi.org/10.2969/aspm/02410137), studies
antipodal distance-regular covers and gives the parameter equation

\[
n-2-a_1=(r-1)c_2.
\]

Here K_n is the base, r the fiber size, and c₂≥1. Thus r≤n−1. Our desired
r=n=q class is outside these hypotheses. At the boundary r=n−1, the
equation forces a₁=0,c₂=1; section3 identifies this boundary with a Moore
graph of degree n and diameter two. Hoffman–Singleton supplies its n=7
instance. The original Moore classification limits this boundary to
n∈{2,3,7,57}, so this subclass cannot give infinitely many parameters.
None of these restrictions rules out arbitrary q-fold covers of K_q.

## 4. Symmetric configurations are not symmetric adjacency matrices

Abreu, Funk, Labbate and Napolitano, *Deletions, extensions, and reductions
of elliptic semiplanes*, Innovations in Incidence Geometry11 (2010),
139–155,
[public article](https://msp.org/iig/2010/11-1/iig-v11-n1-p07-s.pdf), use
“symmetric configuration” for equal numbers of points and lines. Their
Martinetti operation adds a point and a line while replacing specified
flags. Theorem6.2 produces parameters
(q²−αq+β)_(q−α−γ) from a Desarguesian type-C semiplane, with
β≤q−α. These results preserve linear incidence, not a specified polarity
or a symmetric incidence matrix. They are also seeded by finite fields.
They do not state the all-q graph-cover existence needed here.

Davydov, Faina, Giulietti, Marcugini and Pambianco,
*On constructions and parameters of symmetric configurations v_k*,
[arXiv:1203.0709](https://arxiv.org/abs/1203.0709), explicitly describe the
incidence matrices as square zero-one matrices with equal row and column
sums and no all-one 2×2 submatrix. Their general spectrum bound is

\[
k^2-k+1\le E(k)\le E_c(k)\le2L_G(k)+1,
\]

where L_G(k) is a Golomb-ruler length. This establishes existence at much
larger orders and gives finite improvements, but does not provide uniform
v=k²+O(k) self-polar configurations for all k. A separate symmetric
identification of points with blocks remains necessary for our graph.

These observations do not dismiss incidence constructions. They identify
two obligations any use here must discharge: the required near-square
parameters, and a polarity whose induced adjacency has the required
fiber structure. An arbitrary incidence matrix cannot be symmetrized
without checking the codegree condition; `GLOBAL_DESIGNS.md` gives an
explicit small counterexample and a reciprocal-incidence budget.

## 5. Exact residual matrix for the general cover class

The following is a direct derivation from the target definition, not a
literature existence result. Number vertices by fiber and let A be its
q²×q² adjacency matrix. Write J for the all-one matrix, and
K=I_q⊗J_q. Every off-diagonal q×q block of A is a permutation matrix,
and A has zero diagonal blocks.

For i≠j, the block

\[
(A^2)_{ij}=\sum_{k\ne i,j} A_{ik}A_{kj}
\]

has row and column sums q−2. C4-freeness says its entries are zero or one.
For i=j, (A²)ᵢᵢ=(q−1)I_q. Therefore the matrix

\[
R=(q-1)I+J-K-A^2
\]

is symmetric and zero-one. Its diagonal fiber blocks vanish, and every
off-diagonal block has exactly two ones in each row and column. In
particular, R is regular of degree 2(q−1). Also AK=KA=J−K and AJ=JA,
so AR=RA. Each off-diagonal block of R individually splits into two
permutation matrices, but these blockwise splits need not satisfy any
further global compatibility.

This yields an exact completion test. Suppose D is block diagonal, with
every diagonal block a symmetric permutation matrix. Thus D²=I and D
represents an involutory pairing, possibly with fixed points, inside each
fiber. Put B=A+D. Then B is a symmetric incidence matrix of degree q,
with one incidence per fiber in every row. Its rows have the transversal
design codegrees exactly when

\[
\boxed{AD+DA=R.}
\]

Indeed,

\[
B^2=A^2+AD+DA+I=qI+J-K
\]

is exactly the required codegree identity. Conversely, this identity for
B forces the displayed compatibility equation. Completing while keeping
the existing cross-fiber entries and the point groups necessarily fills
one permutation block per diagonal block, so this criterion describes
precisely that kind of symmetric completion.

If it succeeds, the incidence structure is a symmetric transversal design
with q point groups of q points and q² blocks of size q. Adding the q
point groups themselves as blocks yields an affine plane of order q:
points in different groups already lie in exactly one block, points in
the same group now lie in their group block, and every point lies in
q+1 blocks of size q. Thus diagonal completion is substantially stronger
than the original cover request. The q=6 example cannot admit it, since
an affine plane of order six would complete to a projective plane of
order six, excluded by the original Bruck–Ryser Theorem1: 6≡2 modulo4
and its squarefree part has the prime3. See
[Bruck–Ryser1949](https://doi.org/10.4153/CJM-1949-009-2).

The field construction has this extra completion with diagonal matchings
x↦i²−x. An arbitrary cover is only required to have the two-unmatched-
values residual matrices above. Automatically solving AD+DA=R would
incorrectly exclude the q=6 cover. Section7 gives an explicit unbounded
family for which even nonsymmetric permutation-diagonal completion fails,
so automatic completion does not become valid merely by taking q large.

## 6. A nearby named object: generalized conference matrices

Kijung Kim, *On existence of a class of non-commutative association
schemes*, RIMS Kokyuroku1687 (2010), 99–102,
[public original paper](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1687-11.pdf),
defines a generalized conference matrix of index λ over a group of order
r as an (λr+2)-square array with blank diagonal and each pair-row
difference list containing every group element exactly λ times. His
section3 uses the same reflection permutations x↦aᵢⱼ−x when the array
is symmetric and the group is cyclic of prime order. Thus the reflection
cover formulation has a direct precedent, but our q-square array has only
q−2 differences per pair over a group of order q; it is an unbalanced
packing, not one of these balanced conference matrices.

There is a useful conditional transfer: a symmetric index-one generalized
conference matrix over an abelian group of order q has order q+2. Delete
the same two rows and columns. Every pair-row difference list remaining
in the q-square array is still injective, so the remaining array gives a
C4-free reflection cover in our class. This deduction is purely a deletion
argument; it does not prove the prerequisite conference matrix exists.

For comparison, the standard characteristic-two field construction yields
such balanced matrices over the multiplicative group of F_Q with
Q=2^a, group order q=Q−1, and matrix order Q+1=q+2. One can check it
without invoking a classification: label rows by F_Q∪{∞}, put 1 in the
∞ off-diagonal entries, and put u−v in the finite off-diagonal entries.
Characteristic two makes this symmetric. For rows u≠v, the finite-column
quotients (u−x)/(v−x), x∉{u,v}, run through F_Q^*\{1}, and the ∞ column
supplies1. The rows involving∞ also have all nonzero field values once.
Taking discrete logarithms converts the multiplicative entries to a
symmetric additive array over Z/(Q−1). It follows that our reflection
covers exist at every q=2^a−1, including composite parameters.

There is a simpler direct q-square version, independently identified by
the parent and Bridge agents. Index the q fibers by i∈F_Q^*. Coordinates
also range over F_Q^*. Join (i,x) to

\[
\left(j,\frac{i+j}{x}\right),\qquad j\ne i.
\]

Characteristic two makes i+j nonzero for distinct i,j, and every matching
is an involution. For fixed i≠j, the two-step endpoint multipliers through
fiber k are (j+k)/(i+k), for k∈F_Q^*\{i,j}. This map is injective: equality
at k and ℓ, after cross multiplication, gives (i+j)(k+ℓ)=0, hence k=ℓ.
Consequently there are no four-cycles. The two multipliers omitted from
F_Q^* are exactly 1 and j/i. In additive coordinates the matching labels
are aᵢⱼ=log(i+j).

This includes infinitely many non-prime-power parameters: for a≥2,
2^(2a)−1=(2^a−1)(2^a+1) is a product of two coprime odd integers greater
than one, so it has at least two distinct prime divisors. Nevertheless,
every resulting q is one below a prime power. The CRT argument
in `COVER_ROUTE.md` shows that adding this family cannot supply bounded
gaps. General index λ>1 matrices do not directly work: repeated row
differences create four-cycles unless further deletions eliminate every
repetition. No all-q deletion selection with the needed size is supplied.

## 7. The conference family has no fixed-fiber diagonal completion

The direct construction gives more than a small counterexample to an
automatic-completion claim. For every Q=2^a≥8, its q=Q−1 cover admits no
permutation-diagonal completion to a transversal design with the same
point and block groups. In particular, no symmetric diagonal completion
exists. This is an obstruction within this construction, not an
obstruction to the cover itself. The derivation was independently checked
by the Bridge agent.

Let Pᵢⱼ(x)=(i+j)/x, and retain the block notation A,K,R from section5.
The exact missing-multiplier calculation above gives

\[
R_{ij}=I+T_{j/i},\qquad T_\beta(x)=\beta x.
\]

Allow a completely arbitrary permutation block Dᵢ on each diagonal;
D need not initially be symmetric. If B=A+D is a full transversal
incidence matrix, then BBᵀ=qI+J−K, so

\[
AD^\mathsf{T}+DA=R.
\]

Each of the two terms in an off-diagonal block is a permutation matrix.
Thus it selects a perfect matching in the bipartite graph consisting of
the two matchings I and T_{j/i}. Fix a primitive element γ of F_Q^*, and
choose j=iγ. The union I∪T_γ is a single cycle of length 2q: alternating
between its two matchings multiplies the coordinate by γ. A cycle has
exactly two perfect matchings, so each selected permutation must be
I or T_γ.

In particular, the permutation corresponding to the DA block is
Pᵢⱼ∘Dᵢ. Hence Dᵢ itself is a reflection x↦cᵢ/x for some cᵢ∈F_Q^*.
Every fiber i can be paired with iγ, so this holds for all diagonal
blocks. These forced reflections are involutions; consequently D is
symmetric after all.

For general i≠j, the two off-diagonal completion permutations now have
multipliers

\[
\frac{c_j}{i+j},\qquad \frac{i+j}{c_i}.
\]

They must be the two missing multipliers 1 and j/i, in some order.
Their product therefore gives cⱼ/cᵢ=j/i. There is one common
α∈F_Q^* with cᵢ=αi for all i. Put r=j/i. The second multiplier says

\[
\frac{1+r}{\alpha}\in\{1,r\},
\quad\text{or equivalently}\quad
\alpha\in\{1+r,\,1+r^{-1}\}.
\]

This must hold for every r∈F_Q^*\{1}. For fixed α, the displayed condition
allows at most the two values r=α+1 and r=(α+1)^{-1}; if α=1, it allows
none. But the domain has Q−2≥6 elements. This is a contradiction.

Therefore automatic fixed-fiber completion fails at arbitrarily large
parameters, even for this explicit finite-field-derived cover family.
The statement does not rule out a different grouping, relabeling into an
unrelated incidence structure, or an embedding into a larger projective
plane. Indeed the adjacency equation is xy=i+j on nonzero coordinate
pairs. Swapping coordinates identifies this graph with the induced
subgraph on (F_Q^*)² of the usual affine sum-product polarity graph
aa′=b+b′ over F_Q. Thus an explicit larger-order plane construction is
present. The obstruction specifically rules out filling the missing
diagonal matching blocks at parameter q=Q−1 while keeping the cross-fiber
incidences and groups fixed.

## 8. Precise status

The verified Lean equivalence reduces the full root to all-order dense
graph existence. The cover route supplies a concrete sufficient subproblem
with an explicit bounded-gap interpolation theorem. Current finite examples
show that this subproblem is weaker than projective-plane existence at the
same parameter. The standard distance-regular cover results and the
reviewed general configuration existence results do not close it.

The next genuinely decisive advance would be either a construction of
these arbitrary matching covers at parameters forming an eventually
bounded-gap set, or a rigorous structural restriction strong enough to
show that such a parameter set cannot occur. Even the latter would rule
out this particular sufficient construction, not prove Erdős552(ii) for
all C4-free graphs. The root remains open in this work.
