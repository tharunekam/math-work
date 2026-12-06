# Sparse halves in triangle-free graphs of minimum degree at least 28n/83

**Theorem.** Every triangle-free simple graph \(G\) on \(n\) vertices with \(\delta(G)\ge 28n/83\) contains a set of \(\lfloor n/2\rfloor\) vertices inducing at most \(n^2/50\) edges. Equality in the edge bound is possible, for example in balanced complete blow-ups of the five-cycle with all five parts of even size.

Bedenknecht, Mota, Reiher and Schacht proved the conclusion for \(\delta(G)>10n/29\) and for graphs admitting a homomorphism to an Andrásfai graph. The present argument lowers the sufficient minimum degree by \(18n/2407\) relative to their first condition and includes the endpoint. It combines their Andrásfai theorem, the Brandt–Thomassé structure theorem, an earlier unrestricted weighting theorem for the thirteen-vertex Vega graph, and the rational certificate below. The certificate also gives strictly better edge bounds on each of the five higher Vega cases that can occur.

## Reduction to five weighted hosts

For \(n>0\), add edges as long as triangle-freeness permits. The resulting maximal triangle-free graph \(H\) has minimum degree at least \(28n/83>n/3\), and a sparse induced set in \(H\) has at most as many edges in \(G\). The Brandt–Thomassé theorem, in the form of Theorem 5.1 of Łuczak, Polcyn and Reiher, represents \(H\) as a **proper** blow-up of an Andrásfai graph or one of \(\Upsilon_i^{\mu\nu}\), \(i\ge2,\ \mu,\nu\in\{0,1\}\). An Andrásfai blow-up is covered by Theorem 1.2 of Bedenknecht et al. The empty graph on zero vertices is immediate.

For a Vega host \(J\), let \(A\) be its adjacency matrix, \(w_z\) the proportion of vertices in its fibre at \(z\), and \(t=28/83\). Properness gives \(Aw\ge t\mathbf1\) at every coordinate. By Fact 4.2 of Łuczak, Polcyn and Reiher this host has a positive weighting \(q\) of total one with \(Aq=(k/(3k-1))\mathbf1\), where \(k=9i-6-\mu-\nu\). Hence
\[
 t\le q^\mathsf{T}Aw=w^\mathsf{T}Aq=\frac{k}{3k-1}.
\]
The last fraction decreases strictly with \(k\). Thus \(k\le28\). All four index-two hosts embed into \(\Upsilon_2^{00}\), and the earlier Lean theorem for every real weighting of this graph applies after extension by zero. All four index-three variants survive. At index four the sole possibility is \(\Upsilon_4^{11}\), at equality. All larger indices are excluded.

Our labelling places core vertices \(0,\ldots,3i-2\) first and appends the vertices \(a,v,c,u,b,w,x,y\) in this order. Core adjacency means cyclic difference in \(\{i,\ldots,2i-1\}\). Corresponding opposite vertices of the exterior six-cycle see the first \(i\), next \(i\) and final \(i-1\) core vertices. The vertices \(x,y\) see alternate cycle vertices and each other. The superscript deletions remove \(y\) for \(\mu=1\) and \(2i-1\) for \(\nu=1\). This agrees with §4.1 of Łuczak, Polcyn and Reiher.

## Exact degree polytopes

Write \(P_t=\{w\ge0:\mathbf1^\mathsf{T}w=1,\ Aw\ge t\mathbf1\}\). For the five surviving higher hosts, rational elimination verifies that \(A\) is invertible and that \(h=A^{-1}\mathbf1\) is strictly positive. Put \(\rho=(\sum h_z)^{-1}\). If \(t<\rho\), the inequalities before imposing \(w\ge0\) give a simplex with corners
\[
   c_j=t h+(1-t/\rho)\frac{A^{-1}e_j}{h_j}.
\]
Indeed \(s=Aw-t\mathbf1\) satisfies \(s\ge0\) and \(h^\mathsf{T}s=1-t/\rho\); the barycentric coordinates are \(\lambda_j=h_js_j/(1-t/\rho)\). At \(t=\rho\), positivity of \(h\) forces \(s=0\), so that \(w=t h\) is unique.

To intersect the simplex with the coordinate halfspaces, retain feasible corners. For every face with \(s+1\) corners, enumerate the choices of \(s\) clipping coordinates, solve their zero equations together with \(\sum\lambda=1\), and keep the solutions with all \(\lambda>0\) and \(w\ge0\). An interior point of such a face can be a new vertex only when its active clipping equations have rank \(s\) there. Each independent active coordinate has both signs on the face's corners, since a positive convex combination gives zero and the coordinate is not constant on that face. Consequently the pruning in the enumeration cannot omit a vertex. The rational routine also checks every resulting point against the original degree inequalities.

## Interpolating physical halves

A half at \(w\) is a vector \(x\) with \(0\le x\le w\) and \(\sum x_z=1/2\). Its unordered edge mass is \(x^\mathsf{T}A x/2\). Each permutation \(\pi\) supplies a physical half \(s_{v,\pi}\) at a polytope vertex \(v\) by filling coordinates in order until half the mass is used. An order in the certificate is indexed in the increasing list of surviving original vertex labels.

For each host the packet specifies positive integer counts \(a_\pi\), with \(p_\pi=a_\pi/\sum_\sigma a_\sigma\). Let \(M\) be the maximum, over all unordered pairs of vertices \(u,v\) of the polytope including \(u=v\), of
\[
     \frac12\sum_\pi p_\pi s_{u,\pi}^\mathsf{T}A s_{v,\pi}.
\]
For any \(w=\sum_v\lambda_v v\), take \(x_\pi=\sum_v\lambda_v s_{v,\pi}\). It is a physical half at \(w\). Expanding the quadratic form and summing the mixed inequalities yields
\[
 \sum_\pi p_\pi\, x_\pi^\mathsf{T}A x_\pi/2
 \le M\sum_{u,v}\lambda_u\lambda_v=M .
\]
At least one physical half therefore has edge mass at most \(M\).

| Host | Polytope vertices | Orders | Mixed tests | Exact maximum \(M\) |
|---|---:|---:|---:|---:|
| \(\Upsilon_3^{00}\) | 120 | 8 | 7,260 | \(2094774217/110224000000\) |
| \(\Upsilon_3^{01}\) | 41 | 11 | 861 | \(1063739141/55112000000\) |
| \(\Upsilon_3^{10}\) | 41 | 3 | 861 | \(9592817/516675000\) |
| \(\Upsilon_3^{11}\) | 14 | 3 | 105 | \(42267279/2204480000\) |
| \(\Upsilon_4^{11}\) | 1 | 1 | 1 | \(259/13778\) |

All five maxima are strictly below \(1/50\). They are proved upper bounds for the respective optimisation problems. They need not equal the worst minimum over each entire polytope.

## Returning to vertices of the graph

For a half \(x\) at the fibre masses of \(H\), assign selection weight \(x_z/w_z\) to each graph vertex of fibre \(z\). These weights belong to \([0,1]\), sum to \(n/2\), and their unordered graph-edge product sum is \(n^2 x^\mathsf{T}Ax/2\). To round, move mass between any two fractional graph vertices, holding their sum fixed, until one coordinate reaches an endpoint of its allowed interval. The graph-edge sum is concave along this segment, with quadratic coefficient either zero or \(-1\). At least one endpoint does not increase it. Repetition leaves at most one fractional coordinate. For even \(n\) all coordinates are integral; for odd \(n\) discard the remaining half-coordinate. This gives exactly \(\lfloor n/2\rfloor\) vertices. Monotonicity under the edge deletions from \(H\) back to \(G\) finishes the proof.

For sharpness of the edge constant, give every class of a complete five-cycle blow-up mass \(1/5\). By the same two-coordinate concavity calculation, a minimiser can fill two classes and half of a third. If the two filled classes are adjacent, their common edge already contributes \(1/25\). If nonadjacent, every remaining class is adjacent to at least one of them, contributing at least \(1/50\) from the half-filled class. Choosing a third class with just one such neighbour attains \(1/50\).

## Replay and sources

Run `python3 verify_degree_threshold.py global-degree-28-83.json` from this directory. Python's standard library suffices. All Gaussian elimination and comparisons use exact rationals. The physical selections and mixed controls use integer numerators after clearing denominators. The output records all 9,088 vertex-pair tests and can be compared directly with `global-degree-28-83-readback.json`.

- Tomasz Łuczak, Joanna Polcyn and Christian Reiher, *Andrásfai and Vega graphs in Ramsey–Turán theory*, §4.1, Fact 4.2 and Theorem 5.1. [Author manuscript](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111861/pdf/840.pdf).
- Wiebke Bedenknecht, Guilherme O. Mota, Christian Reiher and Mathias Schacht, *On the local density problem for graphs of given odd-girth*, Theorem 1.2 and Corollary 1.3. [Author manuscript](https://www.math.uni-hamburg.de/personen/schacht/2019/Andrasfai.pdf).
- The thirteen-vertex weighting result used above is `Vega13Weighted.sparseHalf`, proved with unrestricted real nonnegative fibre masses. The original objects, source and kernel verdict are retained in this project. [Original acceptance record](../../../release/all-weightings/native-47630315345/fully-weighted-verdict.json) · [Original run](https://github.com/tharunekam/math-work/actions/runs/47630315345).
