# Two-hole clean-run rigidity and even-cycle separators

Continuation of G23 bounded-hole parity, preserving W103's rounded indicator-cut attribution. This is a graph-family obstruction, not the canonical Ramsey root.

## Theorem

Let G be a simple C4-free graph of minimum degree d, with d even, N=d^2+2, and d disjoint d-vertex leave cliques T_i. Assume d>=4 (or assume covered regularity directly, which also allows d=2). Let C be the covered vertices, H={z1,z2}, and F the cross-cell leave graph on C. Write X=N_G(H) intersect C. A component of F is clean if disjoint from X.

Then:
* F has maximum degree two. The exact number p of path components, including isolated vertices, is d+1-e_L(H), where e_L(H) is 0 or 1.
* No path of six consecutive distinct clean degree-two vertices can occur in a path component or a cycle of length at least six.
* Every clean cycle component has length four. A six-cycle component needs at least two vertices of X.
* At most 6|X|+7p <= 19d+7 covered vertices lie outside clean four-cycle components. Thus at least d^2-19d-7 vertices belong to clean cross-cell four-cycles.

### Local matrix identity

Write A,L for original and leave adjacency, D for the original degree diagonal, J for all ones, and U for cell indicator columns. C4-freeness gives A^2=D-I+J-L. Hence [A,L]=[A,D]+[A,J], whose entries on C x C vanish because all covered degrees equal d (by the preceding bounded-hole proof). Also each clean vertex v meets every cell in exactly one original neighbor, so AU has all-one row v. Consequently [A,UU^T] vanishes between two clean vertices. Put E=L-UU^T+I_C, with I_C the covered diagonal. If a covered vertex has F-degree two, it has no leave neighbor among H: its leave degree is at most d+1 by the two-walk count, and its own cell already contributes d-1. For two clean degree-two vertices i,j we obtain
    sum_{w in N_F(j)} A[i,w] = sum_{w in N_F(i)} A[w,j].
Indeed [A,I_C] vanishes on C x C, and the relevant E rows and columns have only the two F-neighbors.

The selected edges D_F=G intersect F have degree exactly one at each clean degree-two vertex: the triangle-free original edges form an even-degree graph on C, a clean vertex has one original edge within its own leave clique, and there are no original neighbors in H. Thus it has odd D_F-degree, at most two.

### Six-vertex obstruction

Use consecutive positions p,a,b,c,e,f,g along a path or cycle (p may coincide with g in a six-cycle). Suppose a,c,f are clean degree-two vertices and the selected edges are ab,ce,fg, with bc,ef not selected. Applying the preceding local identity to (a,c), (c,f), (a,f) gives
    1+A[a,e] = A[p,c],
    1+A[c,g] = A[b,f],
    A[a,e]+A[a,g] = A[p,f]+A[b,f].
All entries are binary. The first two equations force A[a,e]=A[c,g]=0 and A[p,c]=A[b,f]=1; the third forces A[a,g]=1. Together with ab,fg and symmetry this gives the forbidden original four-cycle a-b-f-g-a, whose four vertices are distinct. This only uses three clean alternate vertices. Any run of six consecutive clean degree-two vertices contains three alternate vertices matched in the forward direction (choose the first or the second position to start). Their immediate predecessor and successor exist. This proves the run obstruction. A clean odd cycle is impossible by degree parity; a clean even cycle of length >=6 is impossible by the run obstruction. If a six-cycle has exactly one marked vertex, all other selected degrees are one, hence the marked degree is odd and also one. The selected matching is alternating. Orient the cycle so its three forward-matched vertices exclude the marked vertex, and apply the same local contradiction. Thus a six-cycle requires at least two marks.

### Exact path budget (also for irregular holes)

Let e=A[z1,z2], l=L[z1,z2], s_i=deg_G(z_i)-d, and c_i=deg_C(z_i)=d+s_i-e. Each hole meets each cell at most once, hence 0<=s_i<=e<=1. The leave formula at the holes is ell_i=d+1-(d-1)s_i-e*s_j. For covered v,
    2-deg_F(v)=deg_LH(v)+sum_{z in N_G(v) intersect H} s_z.
Summing gives 2(d+1)-(d-1)(s1+s2)-e(s1+s2)-2l+s1*c1+s2*c2 = 2(d+1-l). The surplus terms cancel since s_i=0 or s_i=e=1. Every path component of a max-degree-two graph contributes exactly two to the total deficit, including singleton paths; cycles contribute zero. Thus p=d+1-l.

On a path with x marked internal vertices, the remaining internal vertices are in at most x+1 clean runs, each of length <=5. The path has at most 6x+7 vertices (also true for singletons). For a cycle of length >=6 with x marks, all clean runs have length <=5 so the length is <=6x. Odd cycles of length 3 or 5 and dirty four-cycles also have length <=6x, since they have at least one mark. Summing over all components except clean four-cycles gives the bound 6|X|+7p. Each hole has at most d covered original neighbors, so |X|<=2d.

## Infinite prescribed separators passing the previous odd-component test, PSD, and all W103 rounded cuts

Modify the doubled affine-line construction in bounded_hole_parity.md. For d=3^m-1, m>=2, use the same nonzero F_3^m labels, antipodal special pairs and two holes. Replace the two disjoint triangles for each affine triple i,j,k by the single cycle
    i0-j0-k0-i1-j1-k1-i0.
Each label still contributes two vertices; each pair of nonantipodal cells still receives exactly two edges; each vertex has one neighbor in each of the other two cells. Leave all special vertices, edges, hole adjacencies and intra-cell cliques unchanged.

The new regular leave L is (d+1)-regular, has F consisting of d(d-2)/6 six-cycles and d two-vertex paths, and has no odd component. The exact path ledger is satisfied because l=1. But each six-cycle demands at least two original-hole-neighbor marks, requiring d(d-2)/3 <= 2d, false for d>8. Thus every m>=3 is excluded; the d=8 case is not excluded by this argument.

PSD: use the same U,E,I_H,V,B as in bounded_hole_parity.md. The new cycle blocks of B=dI-E-I_H are positive definite because E has row sum two on each C6, hence operator norm <=2. The special blocks are unchanged. The inverse vector for label x on each six-cycle is x_i/(d+1)+sum_{j in triple} x_j/((d+1)(d-2)) on both copies of label i, as multiplication confirms: the two neighbors have the other two labels. Thus on the space of vectors constant on the two copies per triple, every previous inverse-vector calculation is unchanged; U^T V^-1 U has exactly the same eigenvalues (constant 1/(d-1), antipodal antisymmetric 1, antipodal symmetric sum-zero 1-4/((d+1)(d-1)(d-2))). The Schur complement proves PSD with nullity d/2.

All W103 rounded cuts: the exact compression proof in bounded_hole_parity.md uses only clique sizes, maximum external degree two on covered vertices, at most two cross edges per cell pair, at most one external neighbor per other cell for each vertex, one hole neighbor per cell per hole, and the hole-hole edge. All these conditions hold verbatim in the modified construction, so every rounded indicator cut passes. No separation from all other previous obstructions is claimed; the Gram matrix is singular and no binary Gram factor is asserted. This is a strict separation from odd-component parity plus PSD plus all rounded indicator cuts and the exact path-count condition. It is not universal forbidden-order nonexistence.

The Lean checker is separately queued for five scalar/local incidence declarations in regular/TwoHoleCleanRun.lean. Do not infer kernel acceptance from dispatch. Full graph-level extraction and the infinite PSD/cut arguments are mathematical.
