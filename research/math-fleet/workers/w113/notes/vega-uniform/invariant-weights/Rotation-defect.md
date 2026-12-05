# Sharp separation of the balanced pentagon faces from rotation-invariant weights

Let \(r=(0\ 12\ 3\ 11)(1\ 7\ 2\ 10)(5\ 8\ 6\ 9)\) and \(\mathcal I\) be the simplex of \(r\)-invariant weights. Let \(\mathcal B\) be the union of the 42 products of class simplices for balanced complete pentagon blow-ups in the original graph. All weights in \(\mathcal B\) have minimum half energy exactly \(1/50\). Then
\[
 \min_{w\in\mathcal B}\operatorname{TV}(w,rw)=2/5,\qquad
 \min_{w\in\mathcal B,\ u\in\mathcal I}\operatorname{TV}(w,u)=1/5.
\]
These distances are for the specified family of sharp pentagon weights.

To prove the first lower bound, for every maximal blow-up face the checker supplies an original cut \(U\). Within class \(C\) each vertex has score \(1_U(v)-1_U(rv)\). For a balanced weighting on the face,
\[
 \operatorname{TV}(w,rw)\ \geq\ w(U)-(rw)(U)
 \ \geq\ \tfrac15\sum_C\min_{v\in C}\{1_U(v)-1_U(rv)\}.
\]
The 42 class-minimum sums are all at least two. This single linear inequality per face works for its whole product of real simplices, including all boundary points. The 42 hosts are exhaustively reconstructed by grouping twin vertices in all 8,192 induced subgraphs and retaining the maximal complete pentagon blow-ups.

For any rotation-invariant \(u\), the triangle inequality gives \(\operatorname{TV}(w,rw)\leq2\operatorname{TV}(w,u)\). Both lower bounds are attained simultaneously at
\[
 w=(0,1,1,0,2,2,2,1,0,0,1,0,0)/10,\qquad
 u=(0,1,1,0,2,1,1,1,1,1,1,0,0)/10.
\]
The first is the balanced mask 1270, and the second is fixed by \(r\).

More precisely, the exact minimum rotation defect over each of the 42 individual maximal faces is \(2/5\) on 26 faces, \(3/5\) on eight, \(7/10\) on four and \(4/5\) on four. For this finer assertion, parameterize each class by all but its first vertex, determining the remaining mass from the class total. The face dimension is at most three. The functions \(w_i-w_{r i}\) cut the product into polytopes on which the defect is affine. A minimum is attained at a vertex, given by independent constraints from the class boundaries and difference hyperplanes. The integer checker solves these systems by Cramer's rule, retains feasible vertices and compares their exact rational defects. It checks 242 distinct face-vertex incidences.

For arbitrary real weights \(v\), the same argument yields \(\operatorname{dist}_{\mathrm{TV}}(v,\mathcal B)\geq\max(0,(2/5-\operatorname{TV}(v,rv))/2)\). Conversely, the preceding symmetry threshold for closed simplices applies to strictly positive inputs as a statement about uniform gaps: mix any of the two sharp subgroup witnesses with an arbitrarily small amount of the uniform weighting and use continuity of the minimum.
