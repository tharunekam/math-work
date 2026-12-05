# Adjacency rank at bounded average-degree deficit

Let G be a simple undirected graph on N nonempty vertices with no four-cycle as a subgraph. Let A be its real adjacency matrix and let m be its average degree. All ranks and eigenvalues below are over the reals. These are paper proofs.

## Exact identity and spectral bound

Let E be the adjacency matrix joining distinct pairs with zero common neighbors, and J the all-ones matrix. Every distinct pair has zero or one common neighbor. Thus the diagonal of A² is the degree sequence, and its off-diagonal entries are those of J−E. For every real a,

    R_a = A² − (a−1)I − J = diag(deg(v)−a) − E.

At v, the number of off-diagonal nonzero entries of A² is the sum of deg(w)−1 over neighbors w of v. Summing over v gives Σ_v deg(v)(deg(v)−1). The diagonal and off-diagonal supports in R_a are disjoint. Consequently

    ||R_a||_F² = Σ_v(deg(v)−a)² + N(N−1) − Σ_v deg(v)(deg(v)−1)
               = N[a² + N−1 − (2a−1)m].

The minimizing real a is m. Put Q = N[N−1−m(m−1)]. Write ρ for the largest absolute eigenvalue of A and omit one occurrence of ρ² when summing its squared eigenvalues. The Hoffman–Wielandt inequality for real symmetric matrices, applied in decreasing eigenvalue order to A² and J+(m−1)I, gives

    (ρ²−(N+m−1))² + Σ_other (λ²−(m−1))² ≤ Q.

This step does not identify the principal eigenvector with the all-ones vector. It applies to irregular and disconnected graphs. If m>1 and 0<ε≤1, the number of eigenvalues other than the one omitted with |λ²−(m−1)|≥ε(m−1) is at most Q/[ε²(m−1)²]. In particular

    nullity(A) ≤ N[N−1−m(m−1)]/(m−1)².                         (1)

There is also a direct proof of (1). On a unit vector x in ker A one has R_m x=−(m−1)x−Jx. Positivity of J and m−1>0 give ||R_m x||²≥(m−1)². Sum over an orthonormal basis of ker A and extend to an orthonormal basis of the full space. The sum over the full basis is Q.

## Consequences at the orders of the Ramsey problem

If m≥√N−C for a fixed C≥0, the pair count and convexity give m(m−1)≤N−1, hence m=√N+O_C(1). Therefore Q=O_C(N^{3/2}) and (1) gives rank(A)≥N−O_C(√N). For every fixed ε>0, all but O_{C,ε}(√N) squared eigenvalues fall in the relative ε-band about m−1. An adjacency construction with rank deficiency growing faster than √N cannot give a bounded-gap sequence, even when the condition is imposed only on the average degree.

For an exact example, take q≥3, N=q²−1, and m≥q. The numerator factor N−1−m(m−1) decreases and the denominator (m−1)² increases throughout m≥q. The right side of (1) is at most (q+1)(q−2)/(q−1)=q−2/(q−1). Thus rank(A)≥N−q+1. The bound covers irregular candidates with m≥q, including those with vertices of degree q−1. The resulting lower bound on rank does not prove their nonexistence.

For comparison with the existing worker estimates, at any lower degree baseline d with N=d(d−1)+1+r, the exact residual norm above takes the form Nr−(2d−1)Σ_v(deg(v)−d). The W18 defect identity, summed excess budget and nonregular variance estimate are earlier work. The rounded rank bound, mean-only formulation and squared-eigenvalue concentration here follow by taking the Frobenius norm and comparing against a rank-one perturbation of a scalar matrix. The scan of the 33 contemporary W18 notes found no earlier rank-nullity or Hoffman–Wielandt calculation. No literature priority or Lean verification of this deduction is claimed. It supplies a necessary condition for a bounded-deficit construction. The Ramsey assertion remains open.

The companion script checks the exact norm identity for multiple baselines, the rational rank bound and the order-specific arithmetic using integer and rational arithmetic. Its finite graph checks supplement the proof.
