# The running minimum of exterior adjacency profiles

Write \(R_k=R(k,k)\). For each \(k\ge1\), consider every graph of order \(R_{k+1}-1\) with neither color containing \(K_{k+1}\). In each such graph consider every inclusion-maximal subset \(M\) on which neither color contains \(K_k\). Record the number of distinct sets \(M\cap N_R(v)\) as \(v\) runs outside \(M\). Let \(T_k\) be the minimum over this nonempty finite class. Let \(A_K=\max_{1\le j\le K}T_j\).

For every pair of graph and maximal subset, each outside class is a monochromatic clique of size at most \(k\). Since \(|M|\le R_k-1\), this gives \(R_{k+1}\le R_k+kT_k\). Also \(T_k<R_{k+1}\), simply by counting vertices. The minimum in the lower comparison is essential: near high growth, the conclusion holds for every allowed critical graph and every one of its maximal old cores.

Sum the adjacent inequalities. For positive \(K\),
\[
 A_K \le R_{K+1} \le R_1 + \tfrac12K(K+1)A_K.
\]
In particular \(A_K\) and \(R_{K+1}\) have identical normalized logarithmic limit points and identical normalized root limit points. The mathematical input is the actual colored-graph structure of the witness classes. Running maxima of the raw increments of an arbitrary sequence alone contain no such statement about all maximal old cores in all extremal graphs.

Let \(r_+\) be the limsup of \(R_k^{1/k}\). Then \(\limsup_k T_k^{1/k}=r_+\). Indeed the upper inequality is immediate. If a base \(b>1\) eventually bounds \(T_k^{1/k}\), the summed estimate bounds \(R_{K+1}\) by a constant plus \(O(K^2b^K)\). If \(K_m\) is a sequence with \(R_{K_m+1}^{1/K_m}\to r_+>1\) and \(j_m\le K_m\) attains \(A_{K_m}\), then \(j_m/K_m\to1\). To see this, for each \(b>r_+\) bound all \(T_j\) by \(C_b b^j\). The finite comparison then gives \((\log r_+)/(\log b)\le\liminf j_m/K_m\). Let \(b\downarrow r_+\). Thus exponentially many distinguishable outside vertices are required at indices relatively close to each sequence of exponential records. This does not prove that \(r_+\) equals the lower exponential endpoint.

## The first three values

\(T_1=1\). At \(k=2\), every (3,3)-critical graph is a five-cycle, the maximal old cores are singletons, and the two exterior colors both occur. Thus \(T_2=2\).

At \(k=3\), exhaustive enumeration in the 17-vertex quadratic-residue graph finds exactly 476 inclusion-maximal old cores. Of these, 136 sets of size four have 10 distinct outside profiles, 68 sets of size four have 13, and 272 sets of size five have 12. All nonsingleton cells have size two. Hence the minimum in this graph is 10. Kalbfleisch proved in 1967 that every (4,4)-critical coloring on 17 vertices is isomorphic to this coloring. The externally classified mathematical value is therefore \(T_3=10\). The program performs the Paley computation directly; the native finite check and the published isomorphism classification have separate provenance. [Kalbfleisch, *A uniqueness theorem for edge-chromatic graphs*](https://msp.org/pjm/1967/21-3/pjm-v21-n3-p11-p.pdf)

For each of the 272 five-vertex cores the outside vertices are covered by the neighborhoods of its ten old colored edges. At the displayed representative, an exhaustive enumeration of all 1,024 edge subfamilies gives eight covers of minimum cardinality five. For fractional covering the optimum is \(9/2\): the accompanying integral dual and primal vectors after multiplying by two give equal objective 9 and satisfy all inequalities. The affine orbit carries these counts to all 272 five-vertex cores.
