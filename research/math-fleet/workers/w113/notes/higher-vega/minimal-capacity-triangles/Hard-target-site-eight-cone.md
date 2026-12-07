# A complete full-dimensional capacity cone on the hard twelve-site Vega support 24542

Use the original sixteen Vega labels and their original adjacency. On the twelve sites
`1,2,3,4,6,7,8,9,10,11,12,14` put any probability capacities. Write P for the polytope in which every independent set has mass at most 2/5, and C={1,2,4,7,8} for the indicated induced pentagon. Every weighting in
\[
  \operatorname{conv}\bigl(\{u_C\}\cup \{y\in P:y_8=0\}\bigr)
\]
admits a physical half of unordered edge energy at most 1/50, where u_C has mass 1/5 on each site of C. The apex itself attains 1/50. These are arbitrary real weights throughout an eleven-dimensional region.

An equivalent direct input test is 0≤5w₈≤1, every site in C has mass at least w₈, and w(I)+(2−|I∩C|)w₈≤2/5 for each independent I. Indeed the mixing coefficient of the apex must be 5w₈; subtracting that amount leaves nonnegative coordinates and precisely the mass constraints just displayed. At the apex the same inequalities and mass one determine the vector without division.

For example, on the twelve displayed sites the positive vector proportional to (78,57,25,78,26,66,49,14,28,16,31,22) has total 490, and greatest independent mass 194/490=97/245. Its mixing coefficient is one half. It uses the original hard support and exceeds the earlier 9/25 whole-support independence cutoff.

## Finite geometric certificate

The full normalized capacity polytope has 310 extreme rays. The opposite facet has 36. Its pulling triangulation coned with the physical pentagon apex comprises exactly the 197 original simplices numbered 27292 through 27488 inclusive, among the 101014 simplices of the full hard polytope. Every bisection replaces one endpoint of a physical edge by its rational midpoint in each of the two children. At a leaf each listed nonnegative-sum-one lottery gives feasible physical half selectors at every corner. Barycentric interpolation with the same lottery works for every point of the simplex.

For a comparison on corner vectors of positive integer masses Sᵢ, half selectors are stored at twice the corner scale. Their raw entries y have sum Sᵢ. The exact matrix tested on a lottery of integer weights p summing to Q is
\[
 G_{ij}=4Q S_i S_j-25\sum_{k}p_k y_{ki}^{T} A y_{kj}.
\]
Entrywise nonnegativity suffices. An optional stronger test takes the same diagonal and replaces each positive off-diagonal entry by zero. If the resulting symmetric matrix is positive semidefinite, then G is nonnegative on all nonnegative vectors. The independent checker uses fraction-free symmetric elimination, verifies exact divisibility, and requires a zero pivot row to vanish on the remaining block. The search heuristic can choose which edge to bisect by recognizing exact balanced physical pentagon blow-ups. The checker uses just the stored rational subdivision and physical endpoint selectors.

All 197 physical root cells were independently replayed from 43 immutable source packets. The replay accepted 1,598 final simplices, 1,401 edge bisections, 16,768 physical lottery terms and 124,644 quadratic controls. Maximum subdivision depth was 12.

The complete raw packets are under [facet-certificates](facet-certificates). Running `node verify_24542_eight_cone.mjs` reconstructs the physical polytope and facet, checks literal capacity and total mass at every corner, requires exactly one checked packet for each of the 197 roots, and recomputes every quadratic polarization using integer arithmetic. The accompanying cone-image table lists the two physical images on every one of the six isomorphic masks. The same calculation lists two images for each of the three masks isomorphic to 56286. Pullback through any separately certified graph homomorphism to one of these weighted supports preserves the bound.

This certificate treats one opposite facet and its physical symmetry images. The unrestricted twelve-site hard target and the unrestricted sixteen-site problem require additional regions.
