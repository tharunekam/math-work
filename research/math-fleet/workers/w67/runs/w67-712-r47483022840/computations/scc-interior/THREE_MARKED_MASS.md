# A side opposite three marked active vertices has mass at most 13/6

Consider the unperturbed limiting minimum of a generic positive linear perturbation in GENERIC_ACTIVE_REDUCTION.md. Use coefficient eight and threshold one. If the opposite side B has exactly three strictly active vertices along the generic sequence, then the limiting mass of A is at most \(13/6\), regardless of the number of vertices in B or the number of marked active vertices in A. Consequently a side of limiting mass greater than \(11/5\) has at least four opposite strictly active vertices. With zero, one or two opposite marked active rows, domination alone bounds the side mass by two. The result in MASS_SQUARE_ELEVEN_FIFTHS.md then precludes three marked active vertices in each side. This route does not require the six-active orientation roster.

## Signatures and finite input

Each A vertex has a distinct nonempty subset \(T_i\subseteq\{1,2,3\}\) of opposite marked predecessors. These labels, the cover and the active sets are kept fixed when passing to the stationary limit. Write \(p_i\) for the A weights and \(b_j\) for the three marked B weights. Their outgoing masses \(u_j=\sum_{i:j\in T_i}p_i\) are at most one. All weights are at most one. If \(A>13/6\), the three singleton labels are present, each with weight above \(1/6\), since the union of the two other marked rows has weight at most two. Every complement of a marked row has mass above \(7/6\) and \(A\le3\). If all doubleton labels are present, ACTIVE_DOUBLETONS.md gives \(A<13/6\). Otherwise, up to permutation of the three bits, the possible sets are
\[
 \{1,2,4\},\quad\{1,2,4,7\},\quad\{1,2,4,3\},\quad
 \{1,2,4,3,7\},\quad\{1,2,4,3,5\},\quad\{1,2,4,3,5,7\}.
\]
Exactly 168 labelled choices of an A strict-active subset occur in these six cases if *every subset*, including the empty and full sets, is tested.

## Bounds inherited from all vertices

Normalize \(r_v=(1-U_v)_+\), \(Z_A=\sum_Ap_i r_i,\ D_A=\sum_Ap_ir_i^2\) and likewise on B. Every B vertex outside the marked three has zero residual at the limit. Thus \(r_j=1-u_j,\ Z_B=\sum b_jr_j,\ D_B=\sum b_jr_j^2\). The marked A vertices have outgoing mass at most one, so \(\sum_{j\notin T_i}b_j\le1\) for each of them. Together with \(0\le b_j\le1\), these constraints describe a polytope whose vertices are among the feasible cube corners and \((1/2,1/2,1/2)\). Indeed the only nontrivial new inequalities are pair sums at most one. A fractional vertex not fixed by active coordinate bounds must be fixed by a cycle of tight pair constraints on its free coordinates; a path or an even cycle permits an alternating displacement. In three dimensions the only such odd cycle is the full triangle.

The full-graph stationarity relations yield
\[
 Z_A+Z_B<1/2,\quad Z_A,Z_B\le1/3,\quad Z_B/2\le Z_A\le2Z_B-(3/2)D_B.
\]
Also \(Z_A\le1/3-D_B/2\) by eliminating \(Z_B\). For each disjoint pair \(T_i,T_k\) whose union label is present, positive same-side curvature forces a selected face with those two endpoints. As shown in ACTIVE_DOUBLETONS.md, \(4p_ip_k\le3Z_A\).

Write \(h_i=p_i r_i\), with \(h_i=0\) for an unmarked A vertex, and \(J_i=\sum_{j\in T_i}b_jr_j\). At every A vertex \(i\) one has \(r_i^2\le2J_i\), and at a marked A vertex \(r_i\le1-\sum_{j\notin T_i}b_j\). The first inequality follows from \(8\widehat m_i=6J_i-3r_i^2\), with \(\widehat m_i\) the sum of the weight products of the other two vertices over all selected faces through i. The marginal at a marked B vertex \(j\) satisfies \(8\widehat m_j=6\sum_{i:j\notin T_i}h_i-3r_j^2\).

## All squares on the marked opposite vertices

Form the induced graph on **all** A vertices and the three marked B vertices; their mutual orientations are completely determined by \(T_i\). The selected faces on these vertices must cover its alternating squares. Each selected local face \(\{u,v,w\}\) consumes \(8p_vp_w\) of the budget \(8\widehat m_u\), and likewise at the other two vertices. It also costs \(8p_up_vp_w\) against the total budget \(1-3(D_A+D_B)\). The global score below one implies this last allowance.

For a selected face with marked opposite endpoints \(j,k\) and A middle vertex i, a separate pair budget charges \(8p_i\). The allowance is
\[
 3\sum_{i\ {\rm marked\ in}\ A: |\{j,k\}\cap T_i|=1}p_i .
\]
This follows by applying the second variation \(e_j-e_k\) at the smooth generic minima and passing to the limit. The squared-residual quadratic coefficient there is three times the active distinguishing mass; the selected-pair coefficient is minus eight times the sum of the middle weights. Every local budget is necessary even when there are additional unmarked B vertices: they can only add to the nonnegative face costs or contribute zero residuals. We never assume the local subgraph itself is stationary.

## Continuous interval certificate

Boxes represent continuous weights by closed intervals with integer endpoints in units \(1/d\). Propagate the linear bounds above by subtracting the other coordinates' interval sums. For \(Z_A\le\sum b_j(2r_j-3r_j^2/2)\) the maximum of the concave factor on each residual interval is attained at its endpoint nearest \(2/3\). Upper-bound the weighted sum once using each coordinate's upper bound and again over the three-dimensional packing polytope described above. Lower bounding \(D_B\) uses its original nonnegative summands. For \(H_i\ge h_i\), use the upper bound on \(p_i\) times the lesser of \(\sqrt{2J_i}\) and the marked outgoing bound, with zero on unmarked A vertices. Then
\[
 \sum H_i\ge Z_A,\qquad h_i\ge \max(0,Z_A-\sum_{k\ne i}H_k).
\]
Divide the latter lower bound by the weight upper bound to get a lower bound on \(r_i\) wherever the weight upper bound is positive. If it is zero the lower bound zero is harmless. For a marked B incoming residual sum use both the upper bounds \(H_i\) on its incoming A vertices and \(Z_A-\sum h_i\) over the complementary lower bounds. Weight products charged by each selected local face are rounded downward using lower corners, and every budget is rounded upward. Integer division and square-root enclosure validate their endpoints by multiplication.

A box closes only when a necessary linear, moment or pair inequality fails, or no local face cover can respect its budgets. Otherwise split an interval into two closed children sharing its midpoint. An unresolved narrow box raises an error. Precision or elapsed time never certifies exclusion.

Run node verify_three_marked_mass.mjs. The first replay uses \(d=120\) and branches on an uncovered square with the fewest affordable faces. The second uses \(d=240\), a different split weighting, a different tie rule and reversed child order. Its independent local graph constructor enumerates and tests all inclusion-minimal covers of the distinct local square configurations: 64 for three singleton labels, 256 with one doubleton, or 1,980 with two doubletons. Adding the tripleton does not change the local squares. Both runs compare all 168 per-mask counts with the receipt. Their interval formulas are shared. The respective node counts are 192,892 and 232,744. These are exact finite computations over outward enclosures, not Lean-kernel checks of the entire enumeration.
