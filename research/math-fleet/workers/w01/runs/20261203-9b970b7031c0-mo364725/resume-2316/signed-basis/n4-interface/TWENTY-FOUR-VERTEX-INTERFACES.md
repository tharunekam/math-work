# Simultaneous binary and ternary bases for third boundaries on at most 24 vertices

Let (A,J) be a finite simplicial pair on at most 24 vertices, E=∂₃(A,J) and Q=∂₄(A,J). Assume im E primitive in its integral triangle-coordinate lattice and ker E=im Q over the integers. Then some column set of E is a basis over both F₂ and F₃. In particular an integral-acyclic four-dimensional complex on at most **25 vertices** admits a completion with complete three-skeleton, acyclic over both fields, using only new top simplices through **any prescribed old vertex**. The completion may depend on the apex. For the application to an absolute spanning three-tree there are at most 24 vertices in the complex itself.

This extends the cut argument of ../PRESCRIBED-APEX-PRIME-PAIRS.md. The proof uses the full cycle represented by each column even when many of its rows have been discarded. The finite final comparison is exact.

## A connected square witness to a failed cut

Color the columns of E red/blue arbitrarily and form C=Eπ_R Q. The integral cut criterion in the cited note shows that failure requires rank₂ C+rank₃ C<rank_Q C. Select a nonsingular square of maximum rational order. Its two field ranks can only decrease. The connected components of its bipartite incidence graph give a square diagonal block decomposition, because its nonzero determinant supplies a perfect matching. At least one nonsingular connected block D also has r₂+r₃<h, where h is **its own order** and the ranks here are those of D. Every subsequent estimate uses that one block.

Extend the facet coloring consistently to every tetrahedron on the vertex set, in particular those of J; dummy vertices may be added for this ambient construction. The full column z_σ at a selected 4-simplex σ is the oriented boundary of the chain consisting of its red tetrahedron facets with the coherent signs from σ. It is an integral two-cycle. The coefficient at a triangle records a crossing between the two colored facets incident there. Hence the full column has at most six signed unit entries. Its restriction to D's selected triangle rows is the given column: any facet of σ incident to a retained triangle must lie outside J.

For any two distinct σ,σ′ their full columns agree up to a common sign on every shared nonzero coordinate. If there are at least two shared triangles, the simplices meet in a tetrahedron τ. When τ is red the only red contribution on each such triangle comes from τ in each simplex. When τ is blue use the negative blue expression instead. This proves the sign assertion, also for a single shared nonzero triangle. Consequently distinct full columns that share a selected nonzero row have nonzero integer inner product. The proof also gives absolute value at most one for all two-by-two minors of D.

Choose r₂ columns spanning the binary column space of D. Its h rationally independent rows remain nonzero with distinct binary row types restricted to these columns. Otherwise spanning gives equality of two full binary row types, and the just-proved two-by-two minor condition forces their signs proportional over the rationals; a vanished binary row would be zero integrally. At most r₂ of the restricted rows have weight one. Each chosen column has at most six entries. Counting incidences therefore gives 2h−r₂≤6r₂ and r₂≥ceil(2h/7).

Integral Smith invariants force the nonzero determinant to be divisible by 2^(h−r₂)3^(h−r₃). In a failed block h−r₃≥r₂+1, giving the lower bound
\[
 |\det D|^2\ \ge\ 9\,4^h(3/2)^{2\lceil2h/7\rceil}.
\]

## Two Gram determinants using the full simplicial geometry

Work on N=24 vertices, padding with isolated labels in the ambient simplex if necessary. Its full real triangle-coordinate space has the orthogonal projection P onto the two-cycles. With H the oriented triangle-to-edge boundary,
\[
 P=I-H^tH/N.
\]
Indeed in the augmented exterior chain representation the simplex boundary is contraction with the all-ones vector, and its adjoint is exterior multiplication with that vector. Their anticommutator is N times the identity, proving the projector formula. Thus the diagonal is α=1−3/N, and off-diagonal entries are ±1/N exactly when two distinct triangles share an edge, zero otherwise. The dimension of this cycle space is binomial(N−1,3), so h≤1771.

Let R be the h selected rows and z₁,…,z_h the h full cycle columns. Pair their exterior product with the exterior product of the coordinate vectors, projecting those coordinate vectors by P without altering the pairing. Cauchy–Schwarz for exterior powers gives
\[
 |\det D|^2\le\det(\langle z_i,z_j\rangle)\,\det P[R,R].
\]
Order the full columns along a growing tree in their selected-row overlap graph; it is connected since D is connected. Each new column z meets an earlier u in a selected row, hence |⟨z,u⟩|≥1 even in **full** coordinates. The first squared norm is at most 6. The squared distance of each later column to the earlier span is at most 6−1/6. Gram–Schmidt gives
\[
 \det(\langle z_i,z_j\rangle)\le6^h(35/36)^{h-1}.
\]

The principal projector block is positive definite since D is nonsingular and that block occurs in the preceding inequality. Its eigenvalues λ belong to (0,1]. On this interval the second derivative of log is at most −1, so
\[
 \log\lambda\le \log\alpha+(\lambda-\alpha)/\alpha-(\lambda-\alpha)^2/2.
\]
Its trace is hα. If d_e counts the selected triangles at the ambient edge e, the squared Frobenius norm of P[R,R]−αI is Σ_e d_e(d_e−1)/N². This uses unique common edges for pairs of distinct triangles. With b=binomial(N,2), write 3h=bu+v where 0≤v<b. Since Σ_e d_e=3h, discrete convexity gives Σ_e d_e(d_e−1)≥bu(u−1)+2uv. Put z=[bu(u−1)+2uv]/(2N²). Summing over eigenvalues gives det P[R,R]≤α^h exp(−z).

## Exact comparison

Use exp(−z)≤(1+z/256)^(−256). For each integer 1≤h≤1771, verify_projector.py checks with rational arithmetic that
\[
 \frac{(6\alpha)^h(35/36)^{h-1}}
 {(1+z/256)^{256}\,9\,4^h\,(3/2)^{2\lceil2h/7\rceil}}<1.
\]
The maximum of these rational upper bounds occurs at h=273 and is less than 759/1000. The upper and lower determinant bounds contradict one another. Thus every cut passes and matroid intersection gives a common basis. For a prescribed apex of a four-dimensional X use (A,J)=(deletion,link) on its remaining vertices and the integral cone quotient of ../APEX-MATROID-OBSTRUCTIONS.md. This is an ordinary, computer-assisted bounded result. An arbitrary number of vertices remains open.
