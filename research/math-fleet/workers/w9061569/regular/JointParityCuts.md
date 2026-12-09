# Joint parity of minimally unsaturated balanced cuts

Independent auxiliary investigation of Erdős 552(ii). W103's ordinary rounded cuts and the preceding parity-balanced cut are prerequisites; the present argument concerns their joint equality structure. No canonical Ramsey solution is asserted.

## Theorem (signed cluster structure)

Let A be any integral symmetric N x N matrix with even diagonal and row-sum vector g. Write B=A^2. Suppose S_1,...,S_m are nonempty pairwise disjoint vertex sets, s_i=|S_i|, and a_i are integers satisfying

    sum_{v in S_i} g_v = N a_i,
    a_i s_i is odd,
    s_i a_j = s_j a_i for all i,j,
    1_{S_i}^T B 1_{S_i} = N a_i^2 + 2.

Define the computable symmetric matrix

    K_ij = 1_{S_i}^T B 1_{S_j} - N a_i a_j.

Then K_ii=2. The graph with vertices i and an edge i--j iff K_ij != 0 is a disjoint union of cliques. In every component of size >=3 there are signs epsilon_i in {+1,-1} with K_ij=epsilon_i epsilon_j for distinct i,j. Every two-vertex component has K_ij in {-2,-1,+1}. If the sum of all entries of K is zero, the matrix, up to simultaneous permutation of its rows and columns, is a direct sum of blocks [[2,-2],[-2,2]]. In particular m is even.

This works for signed integral roots, not merely adjacency matrices. When A is the adjacency of a simple C4-free graph, B=diag(g-1)+J-L, with L the zero-codegree leave. Thus the assumptions and K can be checked entirely from g and L: K_ii = N a_i + s_i(s_i-1) - 2 e_L(S_i) - N a_i^2, and K_ij = s_i s_j - e_L(S_i,S_j) - N a_i a_j for i != j. For a_i=1 the cell is an odd leave clique missing exactly one edge, and has degree total N. Unlike the previous theorem, which excludes a fully saturated odd clique, this theorem constrains interacting minimally unsaturated cells.

### Proof

Put z_i=A 1_{S_i}-a_i 1. Symmetry and the prescribed row sums show that each z_i has coordinate sum zero. The energy hypothesis gives ||z_i||^2=2. Since its entries are integers, z_i has precisely two nonzero coordinates, one +1 and the other -1. The even diagonal and symmetry give that the sum of A 1_{S_i} over S_i is even. Therefore the sum of z_i over S_i is odd: precisely one of its two endpoints lies in S_i. Call that endpoint p_i, the other q_i, and write z_i=epsilon_i(e_{q_i}-e_{p_i}).

Let T be the complement of the union of all the S_i. For i,j define M_ij=sum_{v in S_i} (z_j)_v. The unsubtracted block sums are symmetric. By s_i a_j=s_j a_i, M is symmetric too. If q_i lies in S_j for j!=i, then M_ji=epsilon_i. By symmetry M_ij=epsilon_i, which forces q_j in S_i and epsilon_j=epsilon_i. Thus the indices with q_i outside T are paired reciprocally. The support of each such pair is inside its two own cells; no other vector can meet these cells, since a third index targeting either cell would require a second reciprocal partner. Within a reciprocal pair the inner product is minus the number of shared endpoints, so it is 0,-1, or -2.

Every unpaired index has q_i in T. Distinct unpaired indices have distinct inside endpoints in disjoint cells. Their supports intersect iff q_i=q_j, in which case their inner product is epsilon_i epsilon_j. This gives signed cliques according to the outside endpoint, and no intersections with reciprocal pairs. Since K_ij=z_i^T z_j, the cluster and sign claims follow.

If the sum of all entries of K is zero then ||sum_i z_i||^2=0. Each unpaired vector has an inside endpoint belonging to no other support, impossible. Within each reciprocal pair the sum of the two vectors must itself vanish, since supports of different pairs are disjoint. Hence z_j=-z_i and the pair has K_ij=-2. This proves the last claim.

For example, for a D-regular graph partitioned into D odd cells of equal size s=N/D, each with exactly one missing leave edge, one has a_i=1 and sum_i z_i=0. The cells must therefore pair; a nonpaired cyclic cross-leave pattern is impossible. This is a necessary condition, not an assertion that any such pair pattern has a graph realization.

## Exact 54-vertex separating candidate

Use q=11 and vertices (x,y), 0<=x<=4, y in F_11, except (0,0). The four full fibers S_i (i=1,...,4) have size 11; the short fiber H has size 10. Start with the symmetric binary matrix C indexed by these vertices, C[(x,y),(u,v)]=1 iff y+v=xu mod 11. Retain its diagonal entries. Let y_1,y_2,y_3,y_4=9,4,3,10, cyclically. For each i delete the symmetric edge between (0,y_i) and (i,-y_i), and add the symmetric edge between (0,y_{i+1}) and (i,-y_i). All rows retain their original degrees, 4 or 5. Exact integer multiplication verifies diagonal C^2=g and all off-diagonal entries of C^2 are 0 or 1. The included audit gives the finite certificate, with determinant C=-2598112, det B=6750185964544, and degree sum 266. The prescribed B=C^2 is positive definite, has a square integer determinant and satisfies all ordinary rounded and signed integer norm tests. Set L_uv=1-B_uv for u!=v and L_uu=0.

Each full cell has total prescribed degree 54, and its deviation C 1_{S_i}-1 is e_(0,y_{i+1})-e_(0,y_i). Consequently its K is exactly

    2 -1  0 -1
   -1  2 -1  0
    0 -1  2 -1
   -1  0 -1  2

The four-cycle of nonzero off-diagonal moments is forbidden by the theorem, so there is no symmetric integral even-diagonal square root with the prescribed row sums. In particular this degree vector and leave cannot be realized by a simple graph.

### Separation from all individual two-side parity cuts, not just the four tested cells

Recall F(n,t)=n floor(t/n)^2+(2 floor(t/n)+1)(t mod n). The previous two-side parity bound is the minimum F(s,u)+F(N-s,t-u) over even u in [0,min(t,s(s-1))] with 0<=t-u<=s(N-s). For this candidate, N=54 and 4s<=t<=5s. For every 1<=s<N and each such integer t the minimum equals F(N,t), except if N divides t and (t/N)s is odd, in which case it equals F(N,t)+2. This finite scalar identity is checked exhaustively at 1,484 (s,t) pairs in the audit; the checker enumerates every feasible even u and evaluates exact integers. The unrefined bound follows from C1_S being integer-valued with sum t, so only the integral-mean odd case needs proof. Write a=t/N. Equality in the unrefined bound requires C1_S=a 1. But C is invertible and C1_(S_1 union ... union S_4)=4 1, so the unique solution is 1_S=(a/4) 1_(S_1 union ... union S_4). For a positive integer a and a nonempty indicator this forces a=4, contradicting a*s odd. The energy excess is an even integer, because z=C1_S-a1 is integer with coordinate sum zero and z^2 congruent to z modulo 2. Thus the excess is at least 2. This proves that all individual parity-balanced cut tests, including every subset of the 54 vertices, pass. The joint test nonetheless fails.

The candidate has d=4 and n=N-d=50, with d=floor(sqrt(n)-3), so it is a finite example in the offset-three reduction band. No unbounded-degree family or universal forbidden-order result is asserted. It may fail other historical tests (e.g. modular or trace); no such global claim is made.

## Exact positive controls

The audit enumerates the graph atlas through order seven, checking the eligible disjoint balanced cells for actual simple C4-free graphs. It also constructs a genuine 85-vertex control using the same affine relation with q=17 and five complete fibers; remove all diagonal entries, then add the edges from (0,0) to (1,6),(2,5),(3,11),(4,16). Exact matrix products certify C4-freeness. The four active odd fibers have deviations with a common outside endpoint, so their Gram has diagonal 2 and all off-diagonal entries +1, attaining the signed-clique case. Small atlas examples exercise negative reciprocal overlaps, including -2. The associated Lean candidate proves the abstract induced-path obstruction and two subsidiary algebraic statements; the whole graph-level theorem is not represented as kernel-verified until actual verification occurs.
