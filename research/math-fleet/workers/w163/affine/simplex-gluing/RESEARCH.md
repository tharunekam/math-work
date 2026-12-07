# Sharp shared-direction gluing for two affine simplexes

W163, Erdos161.erdos_161.parts.i. Research only. Input: the exact hyperplane split obstruction theorem at 22bedb058672aa97b68d3336f6d24745bdb1f6df, not a new claim for that result. The root is still open.

**Theorem.** Let B,C be nonempty affinely independent subsets of a binary vector space H, and t outside H. For A=B union (t+C), let delta(A)=dim ker D_A-rank W_A, where D maps represented direction planes to their three nonzero directions and W is the span of tetrahedron rows. Then

    delta(A) <= max(0, floor((min(|B|,|C|)-2)/3)).

The bound is attained for every pair of sizes. More precisely, let G on B have edge xy iff x+y is also a difference of two distinct C vertices. The obstruction is naturally the binary cycle space of G modulo triangle cycles. Every induced cycle of G of length at least four has length at least five. Every component of G outside any such cycle meets that cycle in a clique of size at most two. The long induced cycles constitute a basis of the quotient. For connected G with n>=2, equality in the real bound 3 delta <= n-2 holds exactly for a single edge or graphs obtained from a pentagon by successively gluing pentagons along edges, with no additional edges or vertices.

## 1. Graphic reformulation

Affine independence means no nonempty even subset sums to zero. In particular each direction x+y has a unique representing pair in a simplex. On a simplex X, D_X is the triangle-edge incidence map of the complete graph; every triangle is uniquely represented. Triangle boundaries span the graph cycle space. The kernel of D_X is spanned by tetrahedral boundaries: fix a base vertex and subtract the tetrahedron through it for each non-base triangle; remaining base triangles are independent by their non-base edge coordinates. Thus both B and C are saturated.

Label each edge by its direction. Put J=(B+B) intersect (C+C) minus zero, and let G' be the corresponding graph on C, with precisely the same edge labels J. For any subset F of J, the sum of its directions is the sum of the odd-degree vertices in either graph. The number of such vertices is even. By affine independence, the direction sum vanishes iff F is an even subgraph. Hence the cycle spaces of G and G' on J are identical. In particular, their minimal nonempty cycles correspond to simple cycles. The common represented planes are exactly the triangles in G: a three-edge cycle in one graph is a three-edge cycle in the other. The intersection of im D_B and im D_C is exactly this common cycle space, since each image is the entire cycle space of its complete graph, with coordinates extended by zero. The already proved saturated-slice gluing formula therefore identifies delta(A) with beta(G)=dim Z(G)-dim T(G), where T is the triangle span.

## 2. Two forbidden configurations

**Four-cycle chord.** For a simple four-cycle, the four distinct direction labels have total sum zero, with no proper nonempty vanishing subsum. The three pair partitions into two pairs give three different nonzero pair-sum directions, none an edge label. In each cyclic ordering of these four labels, exactly two of those three directions are realized as diagonals of the cycle. The same four labels form a simple four-cycle in G'. The two sets of two diagonal directions intersect, so at least one diagonal in G is also a difference of C. This proves that every four-cycle of G has a chord.

**Theta closure.** If x,y have three internally vertex-disjoint paths P1,P2,P3 in G, then xy is an edge of G. It suffices to assume they are not already adjacent. The three paths are nonempty and edge-disjoint. Their pairwise unions are simple cycles, and the union has cycle-space dimension two (its number of edges is its number of vertices plus one). Transport edge sets by their labels to Q1,Q2,Q3 in G'. Each pairwise union is a simple cycle. The union Q is connected because each pairwise union is connected and the paths' edge sets are nonempty. At each vertex in Q the three degrees d1,d2,d3 satisfy d_i+d_j in {0,2} for every pair, hence their possible nonzero patterns are permutations of (2,0,0) and (1,1,1). If i vertices have total degree two and b have total degree three, then 2|E(Q)|=2i+3b and |V(Q)|=i+b. Its cycle-space dimension is two, because the common edge-labeled cycle spaces coincide, including after restriction to the union. Thus |E(Q)|+1=i+b+2, forcing b=2. Exactly these two degree-three vertices c,c' have odd degree in Q1 (and in Q2,Q3). The sum of the labels of Q1 is c+c'; the same sum along P1 is x+y. Therefore x+y is a C direction, and xy belongs to G. No use of Whitney's theorem, Menger's theorem, or graph minor decomposition is needed.

## 3. Exact cycle decomposition and sharp bound

Let L be an induced cycle of length ell>=4. By the four-cycle lemma ell>=5. If a connected component U of G-V(L) has two nonadjacent neighbors x,y on L, connect x to y by a simple path through U. Together with the two arcs in L it is a theta, contradicting the absence of xy. Consequently each component's neighbor set S_U is a clique on the cycle, of size at most two; when size two it is an edge. In the connected case it is nonempty.

The cycle-space quotient splits as the direct sum of the quotient on L and the quotients on G[U union S_U]. Indeed, restricting an even subgraph to a component piece leaves only potential odd boundary vertices in S_U. If there are two odd boundary vertices, toggle the shared edge to make that restriction even and toggle the edge in the residual base part. If size one, the boundary is already even. This expresses each cycle as a sum of cycles of the pieces. The sum is direct because any common support between a component piece and the base consists of at most one edge, on which no nonzero even subgraph exists. No triangle uses vertices from different components or a cycle vertex outside its attachment set, so triangle spans split as well. The quotient on L is one-dimensional. Moreover every induced cycle belongs to a single piece: a cycle crossing an edge attachment with nontrivial paths on both sides would have the shared edge as a chord; a singleton attachment cannot be crossed by a simple cycle. Thus the decomposition counts precisely the long induced cycles. If no long induced cycle exists, every simple cycle splits recursively by a chord into triangles, and beta=0.

Induct on n=|V(G)| in the connected case n>=2. If there is a long cycle, apply the decomposition:
    3 beta(G) = 3 + sum_U 3 beta(G[U union S_U])
               <= 3 + sum_U (|U|+|S_U|-2)
               <= 3 + n-ell <= n-2.
The nonempty component pieces have at least two vertices and are smaller, so induction is valid. If there is no long cycle the bound is automatic. Equality requires ell=5, each attachment of size two, and equality in every piece. Iterating gives exactly the edge-glued pentagon structures stated. Conversely each such gluing adds three vertices and one quotient dimension. For disconnected graphs, sum the component bounds (isolated vertices contribute zero); if there is any nonzero defect the sum is at most (n-2)/3. Apply the same argument to G' to obtain the smaller-size bound. The induced-cycle basis assertion also follows by induction and the direct decomposition.

## 4. Explicit extremizers

Let u and the triples (a_j,b_j,c_j) for j=1..q form a basis. Use common vertices 0,u and append, for each j,
    B_j = {u+a_j, u+a_j+b_j, u+a_j+b_j+c_j},
    C_j = {u+b_j, a_j+c_j, c_j}.
Both resulting 3q+2 point sets are affine simplexes: their three vectors in each quotient block modulo u form bases. In one block the five common directions are
    u, a_j, b_j, c_j, u+a_j+b_j+c_j.
In fact their cycle orders on B and C are respectively (u,a,b,c,u+a+b+c) and (u,b,u+a+b+c,a,c). The other five directions of each local simplex are disjoint (equivalently the two cyclic orders have no common neighboring pair). The non-anchor quotient vertices in the two local simplexes are respectively {a,a+b,a+b+c} and {b,a+c,c}; these sets are disjoint. A difference joining two distinct non-anchor blocks has nonzero projection into both blocks; to be common its two projections would have to be shared non-anchor quotient vertices, impossible. Hence G is precisely q pentagons sharing the edge 0u, with no other edges. Its beta is q. For additional one or two vertices needed to reach an arbitrary equal size, append the same fresh independent basis vectors to B and C. They form a clique with 0,u, with no additional cross edges to the non-anchor vertices (disjoint quotient projections again); beta is unchanged. To make the sizes unequal, append fresh independent directions only to the larger simplex, adding no common edge. For smaller size one or two the bound zero is attained by any pair. This gives sharp examples in every pair of sizes, with growing ambient dimension, and shows that linear gluing defects are possible with completely saturated sparse slices.

## 5. Stability for almost-simplexes

For arbitrary nonempty B,C let B0,C0 be any nonempty affine-independent subsets, let J0 be their common directions, J the common directions of B,C, and I the common represented planes of B,C. Set L=im D_B intersect im D_C and g=dim L-rank D_I, the nonnegative gluing upper term in the arbitrary split formula. Every vector in L has zero ambient direction sum. On J0 this condition is equivalent to the common cycle space of B0,C0. Conversely that cycle space belongs to L. Thus L intersect F2^{J0}=Z(G0), and dim L<=dim Z(G0)+|J-J0|. As im D_I contains the triangle span of G0, 
    g <= max(0,floor((min(|B0|,|C0|)-2)/3))+|J-J0|.
The exact earlier split formula gives delta(A)<=delta(B)+delta(C)+g. Taking maximal affine-independent subsets and deleting s_B=|B|-|B0|, s_C=|C|-|C0| vertices bounds |J-J0| by
    choose(|B|,2)-choose(|B0|,2)
      + choose(|C|,2)-choose(|C0|,2),
because a newly shared direction must have a representing pair incident to a deleted vertex on at least one side. In particular bounded affine dependence on both sides allows only a linear additional gluing defect. This does not bound the intrinsic defects of the slices.

## Verification, prior art, and next step

The argument relies only on elementary binary cycle-space facts, the exact prior W163 split theorem, and the explicit basis construction. The graph theory is related to standard cycle-matroid and clique-separator decomposition; no literature priority claim is made. The audit independently tests normalized simplexes through dimension four, random translated simplexes, full tetrahedron and incidence ranks, sharp bouquets through q=30, unequal-size variants, and near-simplex gluing. The stock Lean helpers check the local degree identity, two-diagonal overlap, bound arithmetic and explicit block; they are not a formalization of the full graph theorem or the prize root. No claim of official proof, acceptance, or submission.

This settles the maximum new glue defect for two simplex slices and near-simplex stability, excluding quadratic new defects in this regime. Next: seek slices with many affine dependencies but few internal plane relations, and determine whether their additional shared-direction relation dimension can be leveraged in a nonrandom template. Root remains open.
