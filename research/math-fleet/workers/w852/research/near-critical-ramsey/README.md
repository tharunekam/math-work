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

## Errors in approximate matrices

Suppose a rank-at-most-r matrix disagrees with a critical graph on some off-diagonal entries. Associate an undirected edge to a pair whenever either oriented entry is wrong. After deleting a vertex cover of this error graph, every off-diagonal entry on the retained vertices fits. Restricting the matrix to the retained rows and columns preserves the rank upper bound. The inequality above then forces the cover to have at least R(s−r−1,t−r)−1 vertices, or R(s−r,t−r)−1 if r is nonzero in the field. The endpoints of any maximal matching of errors cover all errors. `fitting_disjoint_errors` gives a single list of pairwise vertex-disjoint erroneous entries whose length is at least the ceiling of half the applicable bound. Its greedy construction works for directed errors and produces the precise set of unmatched vertices. W16 identified the cover consequence.

On the five-cycle, `node errors.mjs` counts the undirected errors of all 961 ordered binary rank-one matrices and the zero matrix. The rank-one cases all have at least four erroneous pairs, vertex-cover number at least two, and maximum matching size exactly two. The zero matrix has five erroneous pairs, vertex-cover number three and maximum matching size two. These are exactly the ranks for which the residual bound can be positive on this graph. `node matching.mjs` also checks all 4,096 loop-free directed relations on four vertices. Across all 30,721 possible maximal greedy executions it checks endpoint distinctness, exact unmatched cardinality and coverage of every directed error.

## The exact five-cycle example

On the five-cycle the minimum number of incorrect unordered pairs over every field is 5, 4, 2 and 0 at rank bounds 0, 1, 2 and at least 3. At rank two only five rotated pairs of disjoint chords can attain the minimum. The matrix on each such support is determined by one nonzero scalar, even with arbitrary directed errors. The full finite theorem, explicit matrices, extremizer counts and known enumeration of invertible exact fits are in [five-cycle.md](five-cycle.md).

## Verification

`RamseyGluing.lean` defines the actual graph, proves the clique decomposition and the exact inequality for `SimpleGraph.classicalRamsey`. The finite Ramsey existence and transport lemmas come from W16's unchanged `Support.lean`, blob `10a78b356b751e3ea398f287eb83b948cfc42569`. `FittingDeficit.lean` applies W16's unchanged `RamseyHollowRank.lean` to principal submatrices. It gives both rank-dependent deficits and both lower bounds on the number of vertices needed to cover errors of an approximate matrix. Its two conclusions allow a rank upper bound and impose no matrix symmetry assumption.

Running `node verify.mjs` checks both exact clique-number identities on 476,740 labeled gluing instances. It also checks the two principal rank caps on every symmetric binary matrix in dimensions zero through six, including all 2,131,019 choices of matrix and diagonal. The full limit in Erdős 77 remains open.

## Twin classes and multipartite graphs

For any field, fitting an arbitrary blow-up in directed entry loss reduces exactly to weighted fitting on its classes, including singleton classes with free diagonals. For unordered pair loss, rank one on complete multipartite graphs has the sharp restricted-to-unrestricted ratio (4A+2)/(3A+1), where A is the number of vertices outside a largest part. Split graphs attain the ratio for every positive A. The universal constant is 3/2. The new source includes the graph-level rank-budget equivalence for zero errors and the representative averaging argument.

See [the proof](twin-classes.md), [Lean declarations](TwinCompression.lean), [the executable](twin-classes.mjs), and [exact finite test counts](twin-class-checks.json). The pinned 16-theorem [native check](https://github.com/tharunekam/math-work/actions/runs/47954351195) records its own verdict.

## Single-split clique supports and the second sharp ratio

An optimal unrestricted rank-one support splits at most one independent class. For a template on t classes this gives an exact O(t² 2^t) arithmetic algorithm. Conditional on x chosen vertices in the split class, the sharp ratio is (4x+2)/(3x+1). The two largest possible positive-distance ratios are 3/2 and 10/7. The second occurs exactly for a two-vertex clique joined to one five-vertex independent class, up to isolated vertices. See the [structural proof and attribution](single-split.md), [16 formal arithmetic lemmas](TwinSingleSplit.lean), [independent executable](single-split.mjs), [3,800,910 profile checks](single-split-checks.json), and [pinned native run](https://github.com/tharunekam/math-work/actions/runs/47959690633).
