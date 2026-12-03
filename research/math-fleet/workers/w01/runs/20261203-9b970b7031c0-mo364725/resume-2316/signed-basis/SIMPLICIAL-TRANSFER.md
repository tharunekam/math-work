# Equivalence with integral spanning trees in every degree

For j at least one, a spanning j-tree of K means a subcomplex with precisely the original faces below degree j, a subset of the original j-faces, no higher faces, and zero reduced integral homology. Allow dimension less than j if K has no cycles to fill in degree j-1. The genuine fixed-vertex extension question holds for every input if and only if every nonempty finite integral-acyclic simplicial complex has a spanning j-tree in each degree j at least one.

For the direction from trees to extensions, let X have dimension n on m vertices and let K denote its combinatorial Alexander dual. In the nontrivial case j=m-n-2 is positive, K is integral-acyclic by duality and contains every face of size at most j. A spanning j-tree of K therefore has full (j-1)-skeleton, and dualizing it yields the required extension of X. If j is zero, K, when nonempty, has a one-vertex integral-acyclic spanning zero-tree; when X is the full simplex it already suffices. In the remaining simple case n=m-2 the acyclic X cannot be the full simplex boundary, so K has a vertex. If n=m-1, X is the full simplex. These cases include all endpoints.

For the converse, let K be finite, integral-acyclic, and lacking a spanning d-tree in some degree. Choose the least such j at most d. Its graph is connected, so j is at least two and a spanning (j-1)-tree T exists. We may first attach two new pendant vertices as a tree at one old vertex, and include the pendant edges in T. This does not change failure in degree j or acyclicity: a putative spanning j-tree contains the entire pendant tree, and deleting it preserves homology. Add further pendant vertices if necessary so that the final number m after the next step is at least j+4 and no old face has size m-1 or m. The extended T is still an integral-acyclic spanning (j-1)-tree.

On these old vertices form D by taking all faces of dimension at most j-2 and, in dimension j-1, exactly the old faces of T and the (j-1)-simplices absent from K. For one fresh vertex w let
$$\Gamma=K\ \cup\ (w*D).$$
The intersection is exactly T, because T contains the entire (j-2)-skeleton of K. Thus reduced integral Mayer–Vietoris gives acyclicity of Γ. Its (j-1)-skeleton is the complete (j-1)-skeleton on all m vertices: faces through w have bases of dimension at most j-2, and old faces are covered by the definition of D. The bound on m ensures neither the cone piece nor the old part has a face of size m-1 or m.

If Z were a spanning j-tree of Γ, its intersections with the two pieces would both contain T, since it retains every (j-1)-face. Their intersection would therefore be T. Reduced Mayer–Vietoris would identify the reduced homology of Z with the direct sum of the reduced homologies of those two pieces. In particular its intersection with K would be a spanning j-tree of K. This is impossible. Hence Γ lacks a spanning j-tree, and it must miss at least one j-simplex, since a full j-skeleton contains the spanning cone tree through any vertex.

Now take the combinatorial Alexander dual $X=\Gamma^*$ on the same m vertices. Absence of all faces of size m-1 from Γ ensures X has all m vertices. Its dimension is exactly $n=m-j-2$ because the smallest nonface of Γ has size j+1. Integral Alexander duality and the universal coefficient theorem give acyclicity. For any allowed integral-acyclic n-dimensional extension Y, the dual $Y^*\subseteq\Gamma$ would be acyclic; the upper dimension bound on Y forces all faces of size at most j into the dual, while the complete (n-1)-skeleton forces its dimension to be at most j. Thus the dual would be a spanning j-tree of Γ, contradicting construction. The preliminary padding changes only the construction of a new input; every hypothetical competing extension has exactly its input's vertex set.

## A sufficient genuine simplicial obstruction from normalized top torsion ranks

Let K₁,K₂ be finite nonempty rational-acyclic simplicial complexes of positive dimensions d₁,d₂. Suppose the finite reduced integral homology groups of the two complexes have disjoint sets of prime divisors, across all degrees. Let $f_i$ be their counts of top-dimensional simplices. For distinct primes p,q suppose
$$
\frac{\operatorname{rank}_{\mathbb F_p}\partial_{d_1}(K_1)}{f_1}
+
\frac{\operatorname{rank}_{\mathbb F_q}\partial_{d_2}(K_2)}{f_2}<1.
$$
Equivalently, the two normalized top Betti numbers over those fields sum to more than one. Such a pair would disprove the original fixed-vertex extension claim.

Indeed let $K=K_1*K_2$ on disjoint vertices, of dimension $D=d_1+d_2+1$. Over each prime field at least one augmented factor chain complex is exact, and the shifted tensor formula for the join gives exactness. Finite generation and universal coefficients give integral acyclicity. Write $P,Q$ for the two actual (possibly rectangular) top boundary matrices. Up to row and column orientations the top boundary of K is the stack of $P\otimes I_{f_2}$ and $I_{f_1}\otimes Q$. Its rational column rank is $f_1f_2$ by top acyclicity. Any full-column unit row minor would have to choose at most $f_2\operatorname{rank}_pP$ rows of the first kind by reduction modulo p and at most $f_1\operatorname{rank}_qQ$ of the second kind by reduction modulo q, contrary to the strict inequality.

If K had a spanning (D-1)-tree Z, the relative chain complex of (K,Z) would be concentrated in degrees D and D-1, on all top faces and the omitted ridges respectively; both relative homology groups vanish since K and Z are acyclic. Its boundary, some row restriction of the actual top boundary of K, would be a square integral isomorphism. This contradicts the preceding rank bound. The construction of Γ above therefore yields a registered counterexample in some degree.

This is a conditional geometric test. The two projective-plane matrices in LINEAR-OBSTRUCTION.md and the smaller quaternion example are not top simplicial boundaries of suitable factors. The criterion alone supplies no such factors and no counterexample to the original.

The integral combinatorial Alexander duality used here is Theorem 1.1 of Björner and Tancer, https://arxiv.org/abs/0710.1172.
