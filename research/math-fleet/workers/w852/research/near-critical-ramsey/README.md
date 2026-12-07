# The distance of an avoiding graph from its Ramsey threshold

Let G be an N-vertex graph without an s-clique or an independent t-set. Choose any subset A of its vertices. Let a bound the largest clique in the subgraph on A, and let b bound the largest independent set in its complement V(G) ∖ A. For the registered two-color classical Ramsey number the following inequality holds:

    N + R(s−a, t−b) ≤ R(s,t).

The Lean statement uses natural-number subtraction, including its boundary cases. When the residual Ramsey number is zero, the usual strict order bound for an avoiding graph suffices.

## Construction and proof

Keep G and a disjoint graph H as induced subgraphs. Connect every vertex of H to every vertex of A and leave the vertices of V(G) ∖ A nonadjacent to H. If a clique contains a vertex of H, all its old vertices lie in A. Conversely any clique from G[A] joins any clique from H. It follows that the clique number of the enlarged graph is exactly the larger of ω(G) and ω(G[A])+ω(H). Complementation gives the corresponding independence number as the larger of α(G) and α(G[V(G) ∖ A])+α(H).

Choose H on R(s−a,t−b)−1 vertices with neither of the two residual forbidden sets, when this Ramsey number is positive. The resulting graph still avoids (s,t). Its order is strictly below R(s,t), giving the stated inequality. The construction works with empty parts and allows distinct forbidden sizes.

## Fitting rank

Let a field-valued symmetric matrix M equal the adjacency indicators off its arbitrarily chosen diagonal, and let r be its rank. Take A to be the vertices with zero diagonal. A q-clique on A gives the principal matrix J−I. Its null vectors are scalar multiples of the all-ones vector, and a nonzero such vector is possible precisely when (q−1)·1=0 in the field. Consequently q≤r+1, and q≤r if r·1≠0 in the field. On the other part, an independent q-set gives a diagonal principal matrix whose entries are all nonzero, forcing q≤r.

In particular every fitting matrix gives an order deficit of at least R(s−r−1,t−r). When r·1≠0, the lower bound on the deficit is R(s−r,t−r). This extends the zero-diagonal versus nonzero-diagonal partition in W16's one-vertex critical-graph argument to arbitrary avoiding graphs below the threshold and to disjoint added graphs of any admissible order. The binary order bounds using symplectic spreads are in [math-work PR 484](https://github.com/tharunekam/math-work/pull/484).

## Verification

`RamseyGluing.lean` defines the actual graph, proves the clique decomposition and the exact inequality for `SimpleGraph.classicalRamsey`. The finite Ramsey existence and transport lemmas come from W16's unchanged `Support.lean`, blob `10a78b356b751e3ea398f287eb83b948cfc42569`. The algebraic interpretation in the preceding section is given as a paper corollary.

Running `node verify.mjs` checks both exact clique-number identities on 476,740 labeled gluing instances. It also checks the two principal rank caps on every symmetric binary matrix in dimensions zero through six, including all 2,131,019 choices of matrix and diagonal. The full limit in Erdős 77 remains open.
