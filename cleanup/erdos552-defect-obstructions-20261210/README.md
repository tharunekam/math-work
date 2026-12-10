# Erdős 552(ii): defect graph obstructions for regular quadrilateral-free graphs

## Scope and provenance

Support scope `even-regular-forbidden-orders` of W68/W103. The exact input is the reduction at c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. The live W68 checkpoint was a726debac468f079323f07ab18724b037bbeba05. The prior W68 degree-four witnesses and W103 adjacency-square identity are inputs, not new results here. W18's defect identity is earlier work, as credited in W103/ADJACENCY_RANK.md. No literature priority is asserted.

The registered H2 asks for arbitrarily large even k and a missing order N in [(k+c+1)^2,(k+c+3)^2) for each c. The first theorem below concerns **smaller** orders and does not establish H2. The second theorem applies throughout the actual bands and excludes disconnected or bottlenecked defect-graph templates, but does not exclude all possible graphs.

## 1. No defect-one regular graph of positive even degree

Let G be a finite simple k-regular C4-free graph, k positive even, on N vertices. Let A be its adjacency matrix, J the all-ones matrix, and D the graph on the same vertices whose distinct pairs have no common neighbor in G. Every pair has at most one common neighbor, hence

    A^2 = (k-1)I + J - D,
    degree(D) = d = N-1-k(k-1).

Here D also denotes its adjacency matrix. In particular A commutes with D. We prove that N >= k(k-1)+3 for k >= 4; and N=k(k-1)+2 is impossible also at k=2.

At defect zero, on the orthogonal complement of the all-ones vector, all eigenvalues of A are ±sqrt(k-1). Since trace(A)=0, the nonprincipal trace is -k. Thus sqrt(k-1) is rational, hence a positive integer a dividing k. But k=a^2+1, so a divides 1, forcing k=2.

At defect one, D is a perfect matching. Write P for its permutation matrix; A commutes with P, so the pair involution is a graph automorphism. The graph induced on the neighbors of any vertex has maximum degree one by C4-freeness. Consequently the number of incident edges contained in a triangle is even. At most one neighbor can be nontriangular, since a nontriangular adjacent pair is a D-edge. Since k is even, all incident edges must be triangular. Thus mates in D are never adjacent in G.

Partition into matched pairs. Between two distinct pairs the adjacency block is invariant under simultaneous swap; it is zero, identity, swap, or all-ones. The last would give two common neighbors to a matched pair, a contradiction. The quotient B is therefore a simple k-regular graph on m=N/2 vertices. On vectors constant on pairs, J acts as 2J_m and P acts as identity, giving

    B^2 = (k-2)I + 2J_m.

If k=2, m=2 contradicts simple degree 2. If k>2, trace(B)=0 implies k + a z=0 for an integer z and a=sqrt(k-2)>0. Thus a is a positive integer dividing k=a^2+2, so a divides 2. Even k forces a=2, k=6, N=32, m=16. Every distinct pair in B has exactly two common neighbors.

### Elimination of the 16-vertex quotient, without relying on a classification theorem

Label the two vertices of each matched pair by bits. Each quotient edge has a bit indicating whether its matching crosses or preserves the labels. Every simple 4-cycle in the quotient must have odd bit sum, since an even sum lifts to a C4 in G.

If the quotient contains a K4, its three distinct 4-cycles have each edge occurring twice. Their required odd sums give 0=1 mod 2, impossible. In particular the graph induced by the six neighbors of any vertex has no triangle. Every vertex of this local graph has degree two (common neighbors of its edge to the center). A simple 2-regular graph on six vertices is a hexagon or two triangles. Thus the local graph is a hexagon.

Choose vertex 0 as center and label the six cycle neighbors 1 through 6 in order. For local indices use x in Z/6, with vertex x+1. There are nine remaining vertices, each joined to exactly two local vertices by the common-neighbor count with 0. For two local vertices, their common neighbors comprise 0, the middle local vertex if they are at distance 2, and otherwise one outer vertex. Therefore the nine outer vertices can be labeled 7+i for i=0,...,8, with attachment pairs P_i={i,i+1 mod 6} for i<6 and P_{6+i}={i,i+3} for i<3.

Every outer vertex has four outer neighbors. For a given outer vertex i and a local index x the number of its outer neighbors whose attachment contains x equals 2 minus the number of indices in P_i adjacent to x on the hexagon. This is because the local vertex x+1 and outer vertex i+7 have exactly two common neighbors. These equations determine the outer graph:

* For P_6={0,3}, the counts at 0 and 3 are both two. The only available pairs containing either 0 or 3 are P_0,P_5,P_2,P_3, respectively two of each. These four must be the outer neighbors of vertex 6 (in outer indexing). Rotation gives the other two opposite-pair rows.
* The forced opposite-pair rows and symmetry of adjacency now determine which opposite-pair vertices neighbor each adjacent-pair vertex. For P_0={0,1}, these are 6 and 7, not 8. Removing their contributions from the six counts leaves one each at indices 2,3,4,5 and zero at 0,1. The remaining two adjacent-pair vertices must be 2 and 4, covering {2,3} and {4,5}. Rotation determines the other five adjacent-pair rows.

In outer indexing the nine rows are

    0: 2 4 6 7
    1: 3 5 7 8
    2: 0 4 6 8
    3: 1 5 6 7
    4: 0 2 7 8
    5: 1 3 6 8
    6: 0 2 3 5
    7: 0 1 3 4
    8: 1 2 4 5

This is a labeling of the classical Shrikhande graph (the other (16,6,2,2) graph is the rook graph). For context see https://jaanos.github.io/tables/graphs/Shrikhande.html and Shrikhande, The uniqueness of the L_2 association scheme, Ann. Math. Statist. 30 (1959), 781–798. The preceding argument does not need that classification.

In the original vertex indexing 0,...,15, the following eleven simple cycles have zero symmetric difference:

    (0,2,1,6)   (0,2,3,4)   (0,3,4,5)
    (0,3,9,4)   (0,5,11,6)  (1,2,7,13)
    (1,7,9,13)  (1,6,11,7)  (2,3,9,7)
    (4,5,11,9)  (7,11,9,13)

Consecutive vertices including last-to-first are edges of the explicitly determined quotient. Each edge in this list occurs an even number of times (checked directly by the verifier). All eleven cycles would have odd bit sum. Summing gives 0=1 mod 2. This excludes k=6 and proves the defect-one obstruction.

This is an elementary finite certificate in the sole remaining degree, not an assumption about external graph tables. The argument agrees with W68's earlier missing orders 13 and 14 for k=4, and additionally covers the defect-zero and defect-one orders at arbitrary even k. These are below the registered bands even for c=0.

## 2. Exact cut identity and forced expansion throughout the registered bands

Let U be any subset of vertices, u=|U|, x=1_U-(u/N)1, and r=ku mod N (0 <= r < N). Write a_v for the number of G-neighbors of v in U. Directly from the matrix identity,

    L_D = d I-D = (N-k^2)I + A^2 - J.

Thus, for the number C_D(U) of D-edges across the cut,

    C_D(U) = (N-k^2) u(N-u)/N + ||A x||^2.

This is an equality, not a mixing approximation. Also ||A x||^2 = sum_v (a_v-ku/N)^2. Among integer vectors a of given sum ku the sum of squares is minimized by entries differing by at most one: replacing a pair a_i>=a_j+2 by (a_i-1,a_j+1) strictly decreases the sum of squares. With ku=Nq+r this gives

    N C_D(U) >= (N-k^2)u(N-u) + r(N-r).

The inequality is valid even at orders below the square. In the registered bands N >= (k+1)^2, so the first term is already positive for every proper nonempty U. In particular D is connected. On 1-perpendicular, L_D has all eigenvalues >= N-k^2, so D has algebraic connectivity at least N-k^2. It cannot be a union of independent defect components.

More strongly, for k>=2 all minimum edge cuts in D isolate one vertex and the edge connectivity is exactly d. Indeed for 2<=u<=N-2 the first term alone is at least 2(N-k^2)(N-2)/N, which exceeds d because

    2(N-k^2)(N-2)/N - d
      = N-k^2-k-3+4k^2/N
      >= k-2+4k^2/N > 0.

Singleton cuts have size d. For vertex separators, if deletion of S separates nonempty U,V partitioning the complement, take the vector y equal to |V| on U, -|U| on V and zero on S. Its sum is zero. Since no D-edges go from U to V,

    (N-k^2)||y||^2 <= y^T L_D y <= |S| ||y||^2.

Thus every vertex separator has size >= N-k^2. Equality would force every vertex of U and V adjacent in D to every vertex of S. If d<k^2, impossible: every vertex of the nonempty S would have at least N-|S|=k^2 neighbors. Hence in that parameter range every vertex separator has size >= N-k^2+1. For each fixed c the condition d<k^2 holds on the entire band for sufficiently large k.

These are structural necessary conditions in the actual H2 band. They do not rule out connected expanding defect graphs.

## 3. Exact regression and remaining work

Run `node verify.mjs`. The finite arithmetic checker enumerates the 70 potential 4-subsets for each outer row (by enumerating all 9-bit masks), tests the six local common-neighbor counts, and assembles symmetric completions with exact pair intersections. It obtains row counts 4,4,4,4,4,4,1,1,1, visits 52 search nodes, and finds exactly one quotient. It verifies all 11 cycle parities by symmetric difference, and separately tests cut identities on 11 regular C4-free examples (cycles, disjoint cycles, projective-plane incidence graphs at q=2,3,5,7). The run performed 8,946 pair-codegree checks, 26,088 exact subset checks, 8,919 strict band-subset checks, and 21,978 band endpoint arithmetic checks. All passed. Subsets are exhaustive at N<=14 and deterministic sampled subsets at larger N. The algebraic proof supplies the universal result, not the regression tests.

No Lean toolchain was available in this connector session. This is a paper proof plus exact executable regression; no native axiom claims or official proof filings. The scope is handed back with a partial checkpoint: the unbounded-even-degree missing order H2 remains open, and the next step is to formalize the defect-cut identity/finite obstruction and seek a band-specific impossibility using additional structure of A and D. No independent review of a registered root statement was performed.
