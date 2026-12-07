# Rank-one fitting is sparse split graph editing

Let G be any finite simple graph. A matrix over a field fits an unordered pair if its two directed entries both equal the 0 or 1 prescribed by G. Diagonal entries are free. For a prescribed set Z of unordered pairs, a matrix of rank at most one can fit every pair outside Z if and only if a single clique and isolated vertices can fit every pair outside Z.

**Proof.** A rank-one matrix is an outer product uvᵀ. Let S consist of vertices i with both uᵢ and vᵢ nonzero. If an edge ij is correct, both directed entries are one, so both endpoints lie in S. If both endpoints lie in S, both entries are nonzero, so the original matrix could not have fitted a nonedge there. Consequently replacing the matrix by 1_S 1_Sᵀ preserves every correct unordered pair. The zero matrix is represented by S empty. Conversely this indicator matrix has rank at most one over every field.

The Lean source uses the same support without selecting a factorization. In a matrix of rank at most one, a nonzero row and a nonzero column have a nonzero intersection. Otherwise two nonzero entries in their respective row and column give a nonzero 2×2 determinant. Take S to be the vertices with both a nonzero row and a nonzero column. The proof then works for any symmetric set of allowed errors and any finite vertex type.

**Edit distance.** Write E(S) for the edges induced by S. The exact minimum error count at rank at most one is

    min_S |E(G) △ E(K_S)| = |E(G)| − max_S (2|E(S)| − binom(|S|,2)).

Every optimum error support equals E(G) △ E(K_S) for some maximizing S. Indeed the rounding only removes errors, so a cardinality optimum must preserve the whole support. Every maximizing S is attained by its indicator matrix. The same argument handles nonnegative pair weights and arbitrary allowed or forbidden edits. A weighted optimum can have additional zero-cost errors.

For a star with m≥1 leaves, the answer is m−1. If S contains the center and s leaves then the cost is m−s+binom(s,2); choosing one leaf attains the minimum. A clique on leaves alone cannot improve it. For paths, the component and cut construction in cycles.md gives every allowed rank.

**Computational complexity.** On input an ordinary graph and an integer budget k, deciding whether some rank-at-most-one matrix has at most k errors is NP-complete for each fixed field, including fields without any chosen effective encoding. The language depends only on the graph and k. The subset S is a polynomial-size certificate which can be checked by counting pairs. The equivalence is the identity reduction from Sparse Split Graph Editing. The known approximation and parameterized algorithms for that graph problem therefore apply directly to the matrix objective. Hüffner, Komusiewicz and Nichterlein give a linear-time factor-three approximation and credit the NP-hardness to Kováč et al. The new argument here is the elementary reduction from this directed field-fitting formulation. [Editing Graphs into Few Cliques, WADS 2015](https://www.uni-marburg.de/de/fb12/arbeitsgruppen/algorith/paper/clique-edit-wads15.pdf).

**Finite corroboration.** The deterministic verifier enumerates 636,955 outer-product factorizations over the fields of orders 2,3,4,5,7. It checks preservation of all correct 0- and 1-pairs at once, then compares the exact optimum from all distinct directed correctness masks with all clique supports for 33,928 graph/field instances. It includes every binary graph on six vertices and one non-prime field. Its inputs are graphs, both orientations of the matrices, and no diagonal constraints.

## Preserving the optimum when the allowed rank increases

Let D_F(G,r) denote the minimum number of unordered errors for any matrix over F of rank at most r. For a budget t and an integer s≥0, adjoin s disjoint cliques of size 2t+2 to G, with no edges between components. Then

    D_F(G,r) ≤ t  if and only if  D_F(G ⊔ sK_(2t+2),r+s) ≤ t.

Extend any witness by s diagonal blocks of all ones, one per clique. Each adds one to its rank and fits every new pair. Conversely consider a witness on the larger graph with at most t errors. There are at most 2t vertices incident to any error, so each added clique has at least two untouched vertices aᵢ,bᵢ. Use every old vertex and the aᵢ as rows, and every old vertex and the bᵢ as columns. The selected submatrix is exactly diag(M_old,I_s): the disjoint endpoints in the same clique force a unit entry, and the cross components force zeros. This avoids the arbitrary diagonal entries. Rank of a submatrix is bounded by rank of the full matrix; hence M_old has rank at most r and at most t errors.

Take t=|E(G)|, an upper bound from the zero matrix. The constructed graph then preserves the *exact* optimal distance as the rank budget changes from r to r+s. Indeed the exhibited upper bound yields a witness with at most t errors, and the same untouched-vertex argument applies to every optimizer. For a decision reduction on input k one can first replace k by min(k,|E(G)|), keeping the construction polynomial even when k is encoded in binary. It follows that the graph error-budget problem at every positive fixed rank is NP-hard over each field. For any fixed finite field it is NP-complete: a polynomial-size field matrix certifies the chosen rank and pair-error count. At rank one the clique certificate works even when field elements lack an effective encoding. The graph-editing hardness is the published result cited above; the reduction uses explicit disjoint row and column representatives.

The padding verifier tests 21,506 exhaustive error supports in the selected small cases. It extracts and checks 64,518 protected identity submatrices over fields of orders 2, 3 and 5, with arbitrary old blocks, independently perturbed orientations and free diagonals. Its command is `node cycles.mjs`.
