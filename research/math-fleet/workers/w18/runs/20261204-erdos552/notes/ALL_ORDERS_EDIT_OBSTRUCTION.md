# All-orders witnesses must change many old edges

Erdős 552(ii), worker w18. These are paper deductions, not additional
Lean declarations. The constants in O_C may depend on the fixed loss C.
They apply to arbitrary witnesses, not only to fields, covers, or regular
graphs. They do not imply that independently chosen witnesses fail to exist.

Consider C4-free graphs of order n with minimum degree at least √n−C.
For the integer version floor(√n)−c used in W18AllOrders, take C=c+1.
All assertions below concern sufficiently large orders.

## 1. A two-order theorem for arbitrary injections

Let G and H be any such graphs at orders n≤N. Choose ANY injection of
the n vertices into the N vertices and denote its image by S. Define D
to count edges of G absent from H on their image, and A to count edges
of H[S] absent from the image of G. Thus

    D−A = e(G)−e(H[S]).

For α=n/N bounded away from zero and one, the following formula holds
uniformly over the graphs and over the injection:

    D−A = (1/2) α^(3/2)(1−√α) N^(3/2) + O_C(N^(5/4)).

In particular a fixed positive fraction of the smaller graph's
edges must be removed. Optimizing the labeling of either graph cannot
avoid this. For a factor-two change in order, the limiting *net*
proportion of the smaller graph's edges removed is 1−1/√2.

### Proof of the uniform induced-density estimate

Write M for the adjacency matrix of H, d_v for the vertex degrees,
δ and Δ for their minimum and maximum, and E for the zero-codegree
matrix with zero diagonal. The elementary two-path bounds in W18Counting
and W18Regularity give

    Δ(δ−1)≤N−1,   M² = J+diag(d_v−1)−E.

Indeed, distinct vertices have codegree zero or one. The degree of
vertex v in the defect graph is N−1−Σ_{u~v}(d_u−1). Since δ≥√N−C,
we have Δ≤√N+O_C(1), W=Δ−δ=O_C(1), and maximum E-row sum
ρ≤N−1−δ(δ−1)=O_C(√N). In particular 2e(H)=N^(3/2)+O_C(N).
For any real x perpendicular to the all-ones vector,

    ||Mx||² = xᵀM²x ≤ (Δ−1+ρ)||x||².

Here |xᵀEx|≤ρ||x||² follows immediately by summing
2|x_u x_v|≤x_u²+x_v² over defect edges. Put L=√(Δ−1+ρ)=O_C(N^(1/4)).
Use x=1_S−α1, so ||x||²=n(1−α). Expanding gives

    2e(H[S]) = α²·2e(H) + 2α xᵀ(d_v)_v + xᵀMx.

The absolute cross term before multiplication by 2α is at most
W n(1−α): for proper nonempty S it is exactly n(1−α) times the
difference of the average degrees on S and its complement. The endpoints
S=∅ and S=V are immediate. Also |xᵀMx|≤L n(1−α). Thus

    |2e(H[S])−α²·2e(H)| ≤ (2αW+L)n(1−α).

Subtract from 2e(G)=n^(3/2)+O_C(n) and divide by two. In fact the
error in the two-order formula is bounded by

    O_C(n+α²N+N^(1/4)n(1−α)).

For N=n+h with √n≪h≪n this refined error is o(h√n), yielding
D−A=(1/4+o(1))h√n for this single pair of witnesses. This is a
statement about net old-edge removal, not about how many new vertices
or edges one may use in an arbitrary reconstruction.

## 2. Telescoping the one-vertex changes

The preceding pairwise estimate has an O_C(N) endpoint uncertainty, so
it does not control each individual change from order n−1 to n. There
is nevertheless a universal amortized obstruction at precisely that scale.

Take witnesses at all orders starting from a fixed n₀. For each step
choose any injection of the old vertices into the new ones, with no
compatibility between successive choices required. Let m_n be the edge
count, let b_n be the degree of the single new vertex, and define D_n
and A_n as above. Then

    m_n−m_(n−1) = b_n + A_n−D_n.

Since b_n=√n+O_C(1) and m_n=n^(3/2)/2+O_C(n), summing gives

    Σ_(n₀<n≤N) (D_n−A_n) = (1/6)N^(3/2)+O_{C,n₀}(N).

In particular even D_n=o(√n) at every sufficiently large step is impossible.
A nested family extending the old graph without deleting any old edges is
therefore impossible. This proves nothing against the existence of a graph
at each order without nesting. Compactness does not turn the latter
statement into a nested family: the lower bound on degrees is not
inherited by restrictions to fewer vertices.

For a window from N to N+H with √N≪H≪N, the same identity gives

    Σ (D_n−A_n) = (1/4+o(1))H√N.

Indeed Σ√n=(2/3)((N+H)^(3/2)−N^(3/2))+O(√(N+H)) by integral
comparison, while the endpoint edge-count difference has main term
one half of the same difference and error O_C(N+H).

## 3. Batches of new vertices

At a step from n_(i−1) to n_i, let h_i be the number of new vertices.
Edges incident to that birth block number

    B_i = Σ_(v new) degree(v)−e(H_i[new]).

The sum of birth degrees is h_i√n_i+O_C(h_i). The internal graph of the
new vertices is also C4-free and has at most
h_i(1+√(4h_i−3))/4=O(h_i^(3/2)) edges (the global two-path bound;
take h_i≥1). Telescoping B_i in place of b_n gives the same leading
constants for bounded gaps. More generally set g=max h_i on an interval
of length H. The internal edge cost is O(H√g); the right-endpoint
Riemann sum for √t differs from the integral by at most H√g, since
√t is 1/2-Hölder. Thus gaps g=o(N) retain the 1/6 leading coefficient
on a long interval from fixed start to N, and the 1/4 coefficient on
windows √N≪H≪N with endpoint orders comparable to N.

## Scope for the root

The two-order result uses only the original near-square and C4-free
conditions. Any proposed augmentation or deletion algorithm for dense
orders must account for these edit costs, even if it globally reorders
the vertices at every step. Independent constructions, or ones that
replace enough old edges, are unaffected. The saturated switch
counterfamilies at q²−1 likewise satisfy these constraints; their
existence on a sparse sequence does not meet the all-orders quantifier.
