# Signed partial vertex splitting: a parity-cover obstruction

Generation 13, exact Erdős 165 root. Auxiliary result only; no claim of literature novelty, new Ramsey coefficient, or registered solution. Unlike false-twin multiplicity switching, the new fibers are edges and the projection of an independent set need not be independent.

## Construction and exact projection

Let H be a finite triangle-free graph with order n and independence number a. Write M(a)=R(3,a+1)-1 and s=M(a)-n. Choose disjoint vertex subsets X,Y. Delete Y and replace every vertex x in X by two adjacent copies x_0,x_1. Every surviving vertex outside X has one copy, labelled 0. Choose an arbitrary bit t_e for every surviving edge e with at least one endpoint in X. Keep edges between old unsplit vertices. For an edge uv with at least one endpoint split, join the available copies with labels i,j exactly when i XOR j differs from t_uv. There are no edges over base nonedges.

The resulting graph F_t has n-|Y|+|X| vertices and is triangle-free: a triangle with three distinct projections gives a triangle in H, while a triangle with two copies of one vertex is impossible, since any other vertex copy is adjacent to at most one of that pair. Each split fiber is an edge, so every independent set in F_t projects injectively. Conversely a vertex set W in H-Y lifts to an independent set of size |W| exactly when W-X is independent and there are labels l:W∩X→{0,1} (extended by 0 on W-X) with

    l(u) XOR l(v) = t_uv    for each edge uv of H[W].

Consequently alpha(F_t) is the largest size of a set W satisfying these conditions. This includes split sets X that are not independent.

If |X|>|Y|+s, the order of F_t exceeds M(a). Thus for **every** signing t there is such a W of size exactly a+1. Taking a subset of an oversized independent set preserves the labels and all constraints.

## Exact affine cover and a sharpened counting inequality

Let E_* be the surviving base edges with at least one endpoint in X, and m=|E_*|. The candidate W range over (a+1)-sets in H-Y with W-X independent. For each candidate put p=|W∩X|, e=|E(H[W])|, c=the number of connected components of H[W∩X] (isolated vertices included), and b=the number of those components adjacent to W-X. Define gamma(W)=e-p+c-b.

For a given W, the map from its p free labels to its e required edge bits is linear over F_2. Its kernel consists precisely of assignments constant on each component of H[W∩X], zero on each of the b components meeting a fixed-zero outside neighbor. The kernel therefore has dimension c-b. The attainable edge-bit vectors have dimension p-c+b, so gamma>=0. On the m signing coordinates, the admissible set A_W is a linear subspace of codimension gamma(W): the unused m-e bits are arbitrary. Its cardinality is exactly 2^(m-gamma(W)), and it always contains the all-zero signing. Under the strict size condition, the subspaces A_W cover F_2^m. In particular,

    sum_W 2^(-gamma(W)) >= 1.

Counting only NONZERO signings removes the common origin and gives the stronger exact finite obstruction

    sum_W (2^(m-gamma(W))-1) >= 2^m-1.                (1)

In particular if m>0 and every candidate has gamma>=r>=1, there must be more than 2^r candidates, since 2^r(2^(m-r)-1)=2^m-2^r < 2^m-1. More precisely if r<m, there must be at least ceil((2^m-1)/(2^(m-r)-1)) candidates. If r=m>0, covering is impossible. The criterion handles all orientations simultaneously, not just the all-opposite (bipartite) or all-equal signing. It is necessary, not sufficient for extremality; no contradiction with the known Ramsey constructions follows without upper bounds on these candidate families.

## Single-vertex splitting and property B

Take X={v}, Y empty, n=M(a). Every candidate W has the form I∪{v}, where I is a maximum independent set avoiding v. Its nonempty trace T=I∩N(v) must be monochromatic under t:N(v)→{0,1}. Conversely every such monochromatic trace allows a lift. Therefore the family of DISTINCT traces T from maximum sets avoiding v is not two-colorable without a monochromatic member (it fails property B). Grouping W by their trace, rather than counting repetitions, yields

    sum_distinct_T (2^(d+1-|T|)-2) >= 2^d-2,

where d=deg(v)>0; the two constant signings belong to every trace event. Also sum_distinct_T 2^(1-|T|)>=1. If all traces have size at least t>=2, there are at least 2^(t-1)+1 distinct traces (or covering is impossible when t=d>1). Indeed for d>1 all trace events share both constant assignments, and the sum bound after removing those assignments is strict at 2^(t-1) terms. This does not assert that singleton traces never exist; if they do, this single-vertex obstruction is automatic.

For arbitrary X,Y and a rank-extremal deletion-critical witness, the strict size condition is |X|>|Y|. If a signing eliminating all candidates can be constructed for some such X,Y, it contradicts exact extremality without any occupancy estimate. The current missing step is a uniform method for choosing X,Y and a signing or bounding the affine cover, using the deletion-critical rank inequalities. No new root solution.

## Formalization and verification scope

The companion Lean module formalizes the triangle-free signed split relation, exact order of its vertex set, injectivity of independent-set projection, the independent unsplit part of a projection, and the oversized split witness for every symmetric signing. The order bound is only the true finite Ramsey envelope for graphs on the constructed pair type; it does not assume an asymptotic formula. The affine counting calculation above is a mathematical proof, not yet a Lean formalization. An independent finite audit checks exact projected rank by parity-component propagation against actual split-graph vertex deletion recurrence, and counts admissible signings versus the component dimension formula. No numerical audit proves an asymptotic bound.
