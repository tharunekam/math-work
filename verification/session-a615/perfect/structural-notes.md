# E64 maximal-root and perfect-root research notes

Session: sess-20261210-0059-a615. These are mathematical derivations and exact finite diagnostics, not a completed Lean classification or a proof that the perfect case is impossible.

## Canonical models: the >=7 shortcut is false

The adjacent `model-root-counts.json` and `model_root_counts.js` record an independent exact reconstruction of all three canonical 35 by 35 incidence matrices. The source is upstream reduction
`Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.lean`,
Git blob `c8d6e2b17edd334aca4e02370ba035aa93f27e95`.

| Model | Root-tail counts over 105 incidence edges | Largest count | C-edges inside the four distant points | Dual distribution |
| --- | --- | --- | --- | --- |
| 0 | 45 roots with 4; 60 with 6 | 6 | 5 vertices with 0; 30 with 2 | 15 vertices with 0; 20 with 3 |
| 1 | 45 roots with 4; 60 with 6 | 6 | 5 vertices with 0; 30 with 2 | 15 vertices with 0; 20 with 3 |
| 2 | 65 roots with 4; 40 with 7 | 7 | 15 vertices with 0; 20 with 3 | Same as point side |

All row and column degrees, binary relations, distant degrees, and all 70 point/dual root-moment identities were checked with exact integer arithmetic. Therefore a universal root-tail lower bound of seven is false. A universal bound of six remains unproved here; the table is not evidence sufficient to infer it.

## Fixed notation

Let B be a 35 by 35 binary matrix of a valid cubic bipartite incidence graph of girth at least ten. Write J for the all-ones matrix and I for identity. The point-collinearity graph has adjacency C = B B^T - 3 I. It is six-regular, every neighborhood is three disjoint edges, and

    C^2 = J + 5 I - D,

where D is the binary four-regular relation of pairs at C-distance three. Let A2 = J - I - C - D be the distance-two adjacency; it has degree 24. C and D commute. Define the dual matrices C' and D' using B^T. The identities B D' = D B and B C' = C B follow by multiplying these definitions.

The rooted tail count at an incidence edge (p,l) is

    e(p,l) = (D B D')[p,l].

Let m(p) be the number of C-edges among the four vertices D(p). The inherited RootMoments development implies

    sum over l incident with p of e(p,l) = 12 + 2 m(p).

The analogous identity holds on the line side.

## All-perfect consequences, and the exact unresolved gap

If every rooted 4 by 4 tail is a perfect matching, D B is binary. Conversely, binary D B makes every normalized rooted tail a matching: if u is in D(p) and p is incident with l, the entry (D B)[u,l] already counts p and equals one; by D B = B D' this is exactly the number of tail neighbors of u in the rooting (p,l).

Binary D B is also equivalent to tr(C D^2) = 0. Indeed,

    ||D B||_F^2 = tr(D (C+3I) D) = 420 + tr(C D^2),

while D B is a nonnegative integral matrix with total entry sum 420. Equality of its sum and sum of squares is equivalent to every entry being zero or one.

Since all relevant entries are nonnegative, tr(C D^2)=0 forces D-neighborhoods of C-adjacent vertices to be disjoint. Moreover C D vanishes on the diagonal, on the support of C, and on the support of D. The C-support statement follows from tr(C^2 D)=0; the D-support statement is tr(C D^2)=0. Thus C D is supported on A2.

For a distance-two pair x,v, the unique predecessor of v toward x and its mate on that original incidence line cannot belong to D(x). The other four C-neighbors of v lie on two original incidence lines. Binary D B permits at most one D(x) point on each, so

    0 <= (C D)[x,v] <= 2.

Both C D and A2 have row sum 24. Hence

    K = C D - A2

is a symmetric integral matrix supported on A2, with entries in {-1,0,1} and zero row sums. Direct multiplication gives

    (C-I) K = 4 I + 3 D - D^2,
    ||K||_F^2 = 420 - tr(D^3).

These identities do not force K to vanish. The right side of the second identity is precisely the deficit from the maximum number of triangles in a four-regular graph.

If K=0, then D^2=4I+3D, and D is a disjoint union of seven copies of K5. Conversely this clique decomposition gives tr(D^3)=420 and therefore K=0. In that case C is the antipodal distance-regular (7,5,1) cover, with intersection array {6,4,1;1,1,6}.

Godsil's *Covers of Complete Graphs*, Advanced Studies in Pure Mathematics 24 (1996), pp. 137-163, explains how a (n,n-2,1) cover gives a projective plane of order n-1. For n=7 this would give a plane of order six. Source:
https://projecteuclid.org/ebook/Download?isFullBook=false&urlId=10.2969%2Faspm%2F02410137

This excludes the antipodal case, but it is not yet an exclusion of all-perfect roots: proving K=0 remains essential. No Lean lemma here asserts that implication.

### Why the low-moment route did not close the gap

Under the all-perfect hypothesis the trace values are

    tr(C)=0, tr(C^2)=210, tr(C^3)=210,
    tr(C^4)=2310, tr(C^5)=7770.

The formally feasible spectrum

    6 once, -1 six times, sqrt(6) fourteen times, -sqrt(6) fourteen times

satisfies these moments. The nonnegative polynomial (x+1)^2 (x^2-6)^2 gives

    tr((C+I)^2 (C^2-6I)^2) - 44100
      = tr(C^6) - 52710
      = 420 - tr(D^3).

It reproduces the triangle deficit rather than proving that deficit is zero. Reusing this moment computation as a contradiction would be invalid.

## Sharper structure if every root has at most five tail edges

Assume 4 <= e(p,l) <= 5 for every incidence edge. The three counts incident with any vertex have even sum by the root-moment identity. Therefore their multiset is either (4,4,4) or (4,5,5), and m(p) is respectively zero or one.

Let E = D B. Every C-edge inside D(p) is counted once by the original incidence line through its endpoints, so

    m(p) = sum_l binomial(E[p,l],2).

Thus each row of E has entries at most two and at most one entry equal to two. Applying the dual argument and E^T = D' B^T proves the same for columns. Consequently

    T[p,l] = 1 exactly when E[p,l]=2

is a partial permutation matrix.

On an incidence edge (p,l), each of the four terms E[u,l], for u in D(p), already counts p and is at least one. Therefore

    e(p,l) = (D E)[p,l] = 4 + (D T)[p,l].

The e=5 incidence edges form disjoint cycles: every vertex on their support has degree two. If t is the number of active point vertices, it is also the number of active line vertices and the number of ones in T. There are 2t edges with e=5. In a normalized edge-rooted tree, the 32 leaves need 64 further incident stubs and the eight excess vertices need 24. If the excess block has e edges, subtracting these two degree counts shows there are 20+e leaf-to-leaf edges. These are exactly the ten-cycles through the central edge. Summing over the 105 edges and dividing by ten gives 252+t/5 ten-cycles, hence t is divisible by five. These restrictions are genuine deductions, but do not yet give a contradiction.

## Formal engineering response

The search already contains numerical reroot/excess pruning; this note does not propose it as a new numerical method. The new helper `lemmas/ClassifierMaxRoot.lean` supplies the missing generic proof interface:

* a finite argmax among all normalized relabelings for any natural-number score;
* reduction of Supports to these maximizing roots;
* preservation of maximality under score-preserving relabelings;
* monotonicity of the tail-edge count under adding incidences;
* sound rejection when marked incidences exhibit a full fixed tree and more tail edges after a relabeling than the current maximal root's upper bound.

Its correctness requires no unproved all-perfect implication and no rootEdges invariance lemma. It uses the tail-cardinality score directly. Full classifier integration and the finite exhaustive certificate remain separate tasks.
