# A degree-free homogeneous-partition and adjacency-rank barrier

Continuation of ../intrinsic-graph-degree/INTRINSIC_GRAPH_DEGREE.md. This is an internal analytic obstruction to full anchor suppression, not a solution of the asymptotic prize statement or a claim of externally adjudicated originality. It handles nonlinear graphs of arbitrarily high intrinsic Boolean degree. The elementary cube-density bound below is standard (cf. the Gowers cube argument in https://eccc.weizmann.ac.il/report/2023/193/ , Lemma 2.23); the application to homogeneous graph partitions, simultaneous Cayley gauges and surviving diagonal planes is the present research step.

## Definitions and theorem

Let V=F₂^m, N=2^m, let t be the old translation-invariant template, and assume it has no internally compatible k-set, k≥4. A graph g on V is said to be homogeneous on a vertex set P if all graph triangle parities on P equal a single c(P) in F₂. This is equivalent to being a vertex switch of a constant-edge graph on P: choose a base vertex and solve for the switch values; the condition is vacuous for |P|≤2. Different parts may have different c(P). By the anchor 3+3 criterion, a plane survives if all four graph triangle parities on it equal t of its direction. Full suppression means there are no such planes.

Suppose V is partitioned into at most M homogeneous parts for g. Write d=ceil(log₂ k), s=2^d, assume d≤m. Then full suppression requires

    N ≤ (s−1) M^(s−1),
    m ≤ (s−1) log₂ M + log₂(s−1).

A stronger exact necessary condition is M^(1−s) ≤ 1−∏_{i=0}^{d−1}(1−2^(i−m)). Thus even for arbitrarily high degree/rank, a construction with unbounded m/k² requires superlinear log₂ M/k for EVERY such partition, including after simultaneous Cayley gauges of the graph and template.

## Proof by affine cubes (all counts include degenerate cubes initially)

For a part P of density δ let C_j(P) be the probability over uniform independent x,h_1,...,h_j∈V that all 2^j points x+Σ_{i∈I}h_i belong to P. For a fixed tuple of j directions define F_h(x) as the product of the 2^j membership bits, and a_h=E_x F_h(x). Since (x,x+h_{j+1}) is an independent uniform pair, C_{j+1}=E_h a_h² ≥ (E_h a_h)²=C_j² by nonnegative variance. Since C_0=δ, C_d≥δ^s. Sum over disjoint parts; the events are disjoint even on degenerate cubes. By convexity (pad with empty parts), the probability of a cube wholly contained in one part is at least Σ δ_i^s ≥ M^(1−s).

The directions are linearly independent with probability p=∏_{i=0}^{d−1}(1−2^(i−m)): each next direction must avoid the preceding span. The degenerate probability is 1−p≤(s−1)/N by the union bound. Thus a uniform affine d-flat lies wholly in one part with probability at least

    F=max(0,(Σ δ_i^s−(1−p))/p) ≥ max(0,(M^(1−s)−(1−p))/p).

The conditional cube distribution really is uniform on affine d-flats: each flat has exactly s choices of origin and ∏_{i=0}^{d−1}(s−2^i) ordered direction bases.

If H is such a flat inside a homogeneous part with sign c, every 2-plane inside H has all four triangle parities c. Under full suppression t(L)≠c for every two-dimensional L in the direction space of H, because H contains an affine plane for each L. Consequently all old triples on H have sign 1+c. This is internally compatible, contradicting |H|=s≥k. Hence F must be zero, proving the claimed inequalities. If d>m the asymptotic application is already trivial (N<k).

## Adjacency rank corollary, invariant under graph switches and Cayley gauges

View a symmetric zero-diagonal adjacency matrix Q as an alternating bilinear form over F₂ on the vector space with formal basis e_x indexed by V. Quotient by its radical; the induced form is nondegenerate of rank r=rank Q. Choose a symplectic basis by repeatedly choosing a pair with pairing 1 and taking its orthogonal complement. Thus r is even, and an isotropic subspace L of dimension r/2 is obtained by taking the first member of each pair. If φ(x) is the image of e_x in this quotient then Q(x,y)=B(φ(x),φ(y)). Partition vertices by the cosets of L containing φ(x), at most 2^(r/2) parts. On a coset u+L the pairing expands as B(u,l_x)+B(u,l_y) because B(u,u)=B(l_x,l_y)=0; all triangle parities vanish there.

Apply the theorem to obtain the necessary bound

    m ≤ (r/2)(s−1)+log₂(s−1).

We may first switch or simultaneously add a Cayley term f(x+y) to the graph and δ_line f to the old template: both preserve all mixed splits, and old internal compatibility is preserved, as proved in ../intrinsic-graph-degree/INTRINSIC_GRAPH_DEGREE.md. In particular the displayed bound holds for the minimum rank over all these representatives, even if the minimizing representative has huge Boolean degree.

For a fixed graph modulo switches the minimum rank is attained by the normalization Q_b(x,y)=g(x,y)+g(b,x)+g(b,y), for ANY b. Indeed if Q is an arbitrary switched representative then Q_b is the Gram form on e_x+e_b, so its rank is at most rank Q. Moreover Q_b is independent of the chosen switch. Applying normalization at a different base to Q_b recovers the normalization there and reversely, so their ranks are equal. The extra minimization over Cayley terms is legitimate only when the simultaneous old-template transformation is performed.

Since k≤s<2k, unbounded m/k² forces r/k unbounded along the successful subsequence (for every representative). This is distinct from the previous degree and affine-edge defect-span rank barriers: it requires no assumption on polynomial form, and the rank is the ordinary full adjacency matrix rank, not the defect span or a rank of a graph cut.

## Quantitative partial suppression and robust approximation

Let g0 admit the above partition and g differ on an ε fraction of unordered distinct vertex pairs (after an arbitrary switch, or after simultaneous gauge of t and g). Let σ be the fraction of uniform affine 2-planes that survive for (t,g). Use F from the cube bound. Every d-flat wholly in one part has at least a 1/binom(k,3) fraction of its old triples with sign c(P): otherwise counting k-subsets fails, since each k-subset must contain at least one such triple (all opposite signs would be internally compatible). Explicitly each such triple lies in binom(s−3,k−3) k-subsets. Each plane accounts for four triples of the same direction, so the same fraction of 2-planes survive for g0 within that flat. For a uniform d-flat and a uniform 2-plane within it the latter is globally uniform, by affine transitivity. Thus σ(g0) ≥ F/binom(k,3).

Each of the six unordered edges of a uniform plane is uniform in the vertex-pair set when sampled in a random ordering. A union bound shows at most 6ε of planes contain any error, yielding

    σ ≥ F/binom(k,3) − 6ε.

Also, a uniform d-flat has at most binom(s,2)ε probability of containing an error, by the same counting. Discard all corrupted d-flats before sampling a plane; on every remaining homogeneous d-flat the same argument applies. This gives the independent bound

    σ ≥ (F − binom(s,2) ε)/binom(k,3).

Take the maximum of these two bounds and 0. Both hold for variable homogeneous signs between parts, and neither requires any polynomial bound. A rank-r approximant gives M≤2^(r/2). This supplies a deterministic obstruction/quantitative test for low-rank approximations to nonlinear lift graphs, rather than treating high Boolean degree alone as sufficient. It is not yet a bound on the size of the largest surviving mixed split, and high partition complexity remains possible.

## Audit and verification scope

The independent audit constructs arbitrary normalized alternating matrices and explicitly factors them by symplectic pivots; tests the rank invariance under normalization at every vertex; samples feature maps and variable-sign homogeneous parts; directly enumerates every cube (including degenerate ones), every plane, and every relevant old compatible subset for the small instances; and checks both robust inequalities with integer arithmetic. It includes cases with strictly positive predicted survival. Exact output:

{"cases":64,"rankChecks":64,"switchChecks":704,"factorChecks":24354,"cubes":1195008,"independentCubes":711648,"homogeneousCubes":178224,"partitionBounds":64,"rankBoundChecks":12,"robustChecks":23,"positiveRobustChecks":5,"variableSignCases":32}

The Lean companion checks elementary local switch, pairing and Boolean parity facts used here. The full vector-space quotient, convex cube-counting and robust theorem are analytic, not kernel-formalized. No official root checker or publication. The mathematical next step is to find a genuine large-rank/high-partition-complexity lift or derive an obstruction to it from the direction-plane constraints. A mere low-rank approximant or high-degree Cayley summand cannot evade this test.
