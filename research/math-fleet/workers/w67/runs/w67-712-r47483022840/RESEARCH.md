# Erdős 712

The registered theorem asks for the limiting density of the largest family of r-element subsets of an n-element set that omits a complete k-vertex hypergraph. It requests an explicit answer for every pair of natural numbers with 2 < r < k.

The source fixes the arguments in the order n, r, k for the extremal number and k, r for the answer. Setting k = 4 and r = 3 recovers the tetrahedron problem. Its conjectured density is 5/9. A proof of convergence alone leaves this value undetermined. The upstream repository already contains an accepted convergence proof in `proofs/Erdos712.erdos_712.variants.limit_exists.lean`.

## Proof work

* `FleetHelpers/Density.lean` gives the exact density predicate, uniqueness, the tetrahedron specialization, and lemmas turning eventual finite extremal inequalities into upper and lower bounds on the limit. These helpers use the registered extremal number and assume convergence where explicitly stated.
* `FleetHelpers/FiniteClique.lean` is the scope for an exact extremal calculation on k vertices and a finite upper bound. The complete r-graph is forbidden. Removing one edge destroys the sole possible k-clique on k vertices.
* `FleetHelpers/Tripartite.lean` is the scope for the cyclic three-part construction for the tetrahedron case. Establish clique-freeness for each finite construction, count its edges, then take its asymptotic density.
* `FleetHelpers/Codegree.lean` is the scope for bounding the total number of pair extensions of a given edge in a tetrahedron-free family. Each external vertex extends at most two of the three pairs.
* The general explicit value and matching upper and lower bounds remain open. Even matching bounds for (4,3) would settle only one parameter pair. Checking a helper does not qualify the root for submission.

## Sources

* [Registered statement and definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/712.lean)
* [Problem listing and prize](https://www.erdosproblems.com/712)
* [Existing convergence proof](https://github.com/lefttosolve2/open-math-agents/blob/f97ead2fcafe1e6643ad7760676cbe567e7fb1a4/proofs/Erdos712.erdos_712.variants.limit_exists.lean)
* [A formalized upper bound for the tetrahedron density](https://arxiv.org/abs/2609.27495)

Full submission uses `proofs/Erdos712.erdos_712.lean` and the catalog's value-question interface. No explicit candidate function satisfying the entire contract is currently known to this worker.

## Quantitative checkpoints

The current sources include the candidate estimates below. They await full compilation and an audit of the exported declarations.

* For every possible limit and every admissible parameter pair, the missing-edge and deletion arguments give an upper bound of `1 - 1 / k.choose r`.
* The finite cyclic three-colour construction supplies the inequality `5 * n.choose 3 ≤ 9 * cliqueExtremalNumber n 3 4`. Averaging over all vertex colourings avoids a divisibility condition on n.
* In a tetrahedron-free family each external vertex completes at most two pairs of any edge. Summing the three pair-codegrees over the edges and applying Cauchy–Schwarz gives the finite bound `9 * H.card ≤ n.choose 2 * (2*n - 3)`.
* The balanced blow-up of an r-uniform clique-free family with m vertices and e edges gives at least `e * t^r` edges on `m*t` vertices. Every clique in the blow-up projects injectively onto a clique of the same order. The complete (k−1)-partite construction uses this to bound the density from below by `r! * (k−1).choose r / (k−1)^r`.

The upper bounds in this checkpoint leave a gap even for the tetrahedron. None supplies a full value-question submission.
