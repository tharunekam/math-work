# Five-cycles through an edge in a graph with no four-cycle

W103 previously derived the exact regular identity and kernel-checked the edgewise lower bound in [EdgePentagons.lean](https://github.com/tharunekam/math-work/blob/d302b796781da8df737d4f9d095d8d602c002652/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/pentagons/EdgePentagons.lean). The regular formula below is the same identity after substituting t(u)=k−2T(u) in [W103's account](https://github.com/tharunekam/math-work/blob/d302b796781da8df737d4f9d095d8d602c002652/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/pentagons/PENTAGONS.md). This packet extends it to irregular graphs, sums the terms globally, and tests the irregular formula independently. TriangleFreePentagons.lean formalizes the sharp triangle-free specialization with W18's zero-codegree leave.

Let G be a finite simple graph on n vertices with no (possibly non-induced) four-cycle. Its leave D joins distinct vertices precisely when they have no common G-neighbor. Write d_D(u) for the degree in D, T(u) for the number of triangles through u, and P(u,v) for the number of unoriented simple five-cycles through an edge uv. For each edge,
    
    P(u,v) = n − d_D(u) − d_D(v) + |N_D(u) ∩ N_D(v)|
             − 2 T(u) − 2 T(v) − ∑[w ∈ N_G(u) ∩ N_G(v)] (deg_G(w) − 3).

The sum contains at most one term. The identity also holds for irregular or disconnected graphs. The proof uses integer arithmetic.

Let Z(u) be the set of z distinct from u with a common G-neighbor with u. For every z in Z(u) ∩ Z(v), there is a unique four-step walk u,a,z,b,v. Two different choices for a or b would give a four-cycle. The walk closes with the edge vu. Each simple pentagon through uv arises exactly once in this orientation, with its vertex opposite the edge at z.

A walk fails to be simple precisely if a=v, b=u, or a=b. Let t be the number of common neighbors of u,v, either zero or one. The first exceptional set has size 2 T(v)−t. Its elements are the vertices z other than u on edges vz in a triangle through v. Each such edge lies in only one triangle. The second exceptional set similarly has size 2 T(u)−t. The intersection of these two exceptional sets consists of the t common neighbors of u and v. The third exceptional set is disjoint from both and, for each common neighbor w, consists of the deg_G(w)−2 neighbors of w other than u,v. These account for every possible collision, since z differs from both endpoints and the original graph has no loops.

The complement of Z(u) is the disjoint union of {u} and N_D(u). Inclusion-exclusion therefore gives
    
    |Z(u) ∩ Z(v)| = n − d_D(u) − d_D(v) + |N_D(u) ∩ N_D(v)| − 2t.

Subtracting the exceptional walks proves the formula.

## Regular graphs in the registered band

For a k-regular input, write s=1+k(k−1). The distinct nonreturning two-step endpoints give d_D(u)=n−s for every u. An edge's contribution from triangles then depends only on its endpoints and whether it lies in a triangle. If the graph is triangle-free, the exact count is
    
    P(u,v) = 2s − n + |N_D(u) ∩ N_D(v)|.

In general at most floor(k/2) triangles contain any given vertex: their pairs of neighbors are disjoint. For k≥3 one obtains the uniform bound
    
    P(u,v) ≥ 2s − n − 2k − (k−3) = 2k² − 5k + 5 − n.

Thus at fixed c every edge of a four-cycle-free k-regular graph in the registered band is in at least k²−(2c+11)k−(c+3)²+6 distinct five-cycles. For example, k≥4(c+6) makes the bound positive. The calculation uses integrality and n<(k+c+3)². This forces abundant odd cycles even when triangles occur.

Summing the edge identity, letting m be the edge count, T the triangle count, and P the five-cycle count of G, gives
    
    5P = m(2s−n) + ∑[uv ∈ E(G)] |N_D(u) ∩ N_D(v)| − 9(k−1)T.

Every pentagon contributes once at each of its five edges. Each triangle contributes k times at each of its three vertices and once at each of its three edges to the two triangle terms. This also yields a congruence modulo five for a candidate leave.

## Reproduction

Run `python -I spectral/check_pentagons.py` from the packet directory. The program separately enumerates unoriented simple five-cycles by walking forward from their least vertex. It compares the counts against the formula at every edge of every labelled C4-free graph through six vertices, the fifteen archived degree-four witnesses, and eight deterministic nonregular subgraphs of each witness. The JSON receipt reports the actual numbers and how often omitting each correction changes the answer. These finite tests support the proof and do not establish a missing order for unrestricted graphs.
