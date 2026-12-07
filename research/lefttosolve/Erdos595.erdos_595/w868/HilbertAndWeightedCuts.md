# A necessary finite weighted-cut condition for Erdős 595

Let a graph be *covered* if its edges admit a colouring by natural numbers with no monochromatic triangle. This is equivalent to the registered countable triangle-free cover predicate. If a graph fails to be covered, then for every ε > 0 some finite subgraph admits nonnegative edge weights of total mass one for which **every cut has weight at most 1/2 + ε**. The conclusion applies in particular to any witness for the original K₄-free problem. The edge weights are part of the statement.

## Hilbert representations

Suppose vertices x carry vectors vₓ in a real Hilbert space and adjacency implies ⟨vₓ,vᵧ⟩ < 0. Fix a Hilbert basis. Every vector has at most countably many nonzero coordinates by square summability, including in nonseparable spaces. Expanding a negative inner product in that basis gives a shared coordinate with opposite signs. Associate one such coordinate symmetrically to each edge. In the edges assigned to a fixed coordinate, its two signs define a bipartition.

Number the support of each vertex injectively by natural numbers. Fix a linear order on the vertices. Label each edge by the two local numbers of its assigned coordinate in order of its endpoints. In a monochromatic triangle x < y < z the equal numbers at x force xy and xz to use the same coordinate, and the equal numbers at z force xz and yz to use the same coordinate. The three vertices would have pairwise opposite signs there. This proves coverability without a dimension bound or uniform angular gap. It is an application of the worker's local home-colouring theorem. A version of the local-to-global Ramsey argument for finite palettes appears in Section 7 of Gyárfás, Lehel, Nešetřil, Rödl, Schelp and Tuza, *Local k-colorings of graphs and hypergraphs*.

The ordinary Lean source at `experiments/HilbertCover.lean` proves this assertion against `Erdos595.IsCountableUnionOfTriangleFree`. The consequences below have written proofs. The Hilbert theorem's checker receipt applies to the two Lean declarations and their four imported local-cover audits.

## From finite Gram matrices to one Hilbert space

Fix δ > 0. Suppose every finite induced subgraph has unit vectors in a real Hilbert space with ⟨vₓ,vᵧ⟩ ≤ −δ on edges. In the compact product [−1,1]^(V×V) impose the closed conditions of symmetry, diagonal one, positive semidefiniteness on each finite principal submatrix, and the edge inequalities. Every finite subfamily of the conditions concerns only finitely many vertices. A Gram matrix on their induced subgraph meets it and its unused entries can be filled arbitrarily. Compactness supplies a single kernel K meeting all conditions.

Give the free real vector space on V the bilinear form with matrix K. Every vector has finite support, so the form is positive semidefinite. Cauchy–Schwarz gives that each vector of zero squared norm is orthogonal to every vector. Quotient by that null space and complete. The images of the coordinate basis are unit vectors with Gram matrix K. The Hilbert theorem applies. In particular, a noncoverable graph has unbounded vector chromatic numbers among its finite induced subgraphs, with the usual edge inequality −1/(k−1) for a vector k-colouring. This implication concerns a *uniform* finite-subgraph bound.

## From finite weighted cuts to finite Gram matrices

Take the contrapositive of the first paragraph. If its conclusion fails for some ε > 0, then on every finite subgraph with at least one edge, every probability distribution on the edges admits a cut of weight greater than 1/2 + ε. In the finite zero-sum game with cuts against edges, use the cut indicator of the selected edge as payoff. The minimax theorem gives a distribution on cuts which cuts each edge with probability at least 1/2 + ε. An edgeless subgraph imposes no edge inequalities.

Choose a sign on each side of each cut. Associate to vertex x its ±1-valued function σₓ on this finite probability space. Its L² norm is one and its inner product with σᵧ is 1 − 2 Pr[xy is cut]. Thus the finite Gram bound holds with δ = 2ε. The preceding construction covers the entire graph. A random cut gives every finite weighted graph a cut of weight at least 1/2, so the stated certificates approach the general lower bound.

## Probability-algebra example

Let vertices be positive-probability events on an arbitrary probability space, joining two events only if their intersection is null. The centred indicators v_A = 1_A − Pr(A) in real L² satisfy ⟨v_A,v_B⟩ = −Pr(A)Pr(B) < 0 on every edge. These graphs are covered even when the probability algebra has arbitrarily large density and the event probabilities have no uniform lower bound. Restricting the events to probabilities greater than 1/4 gives a concrete K₄-free example class, since four pairwise essentially disjoint such events would have total probability greater than one.

## References

- Karger, Motwani and Sudan, *Approximate graph coloring by semidefinite programming*, for vector colouring and its positive semidefinite formulation. https://people.csail.mit.edu/karger/Papers/color.pdf
- Šámal, *Cubical coloring — fractional covering by cuts and semidefinite programming*, for fractional cut covers. https://doi.org/10.46298/dmtcs.2134
- Gyárfás et al., *Local k-colorings of graphs and hypergraphs*, Section 7. https://www.renyi.hu/~gyarfas/Cikkek/28_GyarfasLehelNesetrilRodlSchelpTuza_Localk-ColoringsOfGraphsAndHypergraphs.pdf
