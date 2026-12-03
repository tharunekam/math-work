# Lean source review

The eight normalized-growth declarations and twenty-two new finite-cover declarations remain uncompiled. The recorded compiler success for run 46364122039 belongs to its original source and guards.

## Normalized growth

I recomputed all five overlay file identities, the exact H1 proof identity and all three replay digests. They match the prior preflight. The complete accepted H1 precedes the extra aliases in the same module. This matters because the aliases use its private positive-index bounds and existence proof. A previous owner run compiled the first alias. The new attainment alias reduces to membership of the infimum in the same inhabited set of orders.

For the two finite sums, the pinned `Finset.card_eq_sum_card_fiberwise` partitions the chosen finite set through a map into the entire color palette. Its summands are exactly the filtered color classes in the source. In the first sum their combined cardinality is the whole graph order. In the last sum it is the order left after removing the closed neighborhood. Each such class can be deleted together with the center. The condition `2 ≤ k` supplies a color for the isolated center when proving the corresponding deletion bound. The multiplicative and additive conclusions follow by cancellation in the naturals.

The headroom in proof elaboration remains unknown. The induced subtypes, local neighborhood instance, dependent color assignments, fiber-sum rewriting and automation still require pinned compiler replay. No source edit to the five-file overlay was warranted by this inspection.

## Independent neighborhood covers

For every original color assignment and proposed omitted color, failure of the neighborhood-cover criterion would give every vertex an alternative color absent from its neighborhood. Recolor the vertices of the proposed color. They form an independent set. On each edge with one recolored endpoint the other endpoint keeps its old color, which the chosen alternative avoids. This yields a proper coloring omitting a color. It contradicts surjectivity for an exact optimal coloring by pinned `SimpleGraph.chromaticNumber_eq_iff_forall_surjective`. An empty palette has no proposed omitted color. For a one-color palette and a nonempty graph, the vertex witness has no other color to hit. The chromatic extension lemma retains the positive-palette hypothesis of the compiled prefix.

The finite cover uses the inverse of `Fintype.equivFin` to index every neighborhood of the base. Triangle-freeness supplies independence. Each finite cover contributes its actual size to `coverSizes`. This proves the set is inhabited before `Nat.sInf_mem` supplies attainment. The guard verifies the three new definitions by reflexivity, including the literal natural-number infimum. Every new theorem has its own independently typed guard. The pinned implementation of `Type*` gives distinct universe levels to the grouped variables in `covers_reindex`.

## Cover transport and construction

Pulling a coloring back through a graph isomorphism transfers the color witnesses forward. Pulling adjacency back through the inverse preserves independence of the transported sets. The proof uses the pinned declarations `RelIso.symm_apply_apply` and `SimpleGraph.Hom.map_adj` on `e.symm.toHom`. The revised proof contains both spellings. Reindexing an arbitrary finite family by its cardinality gives an upper bound on the independent-cover minimum.

The compiled decomposition isomorphism sends the extension to the original graph, so clique-freeness pulls back. The compiled noncolorability equivalence provides the canonical cover regardless of the chromatic number of its base. Conversely, a cover attaining the minimum builds an extension of exact successor chromatic number. Its vertex type has the order of the base plus the number of clones plus one apex. Transporting that extension onto `Fin n` provides the particular witness for the literal infimum bound. No existence hypothesis about all minimum graphs enters this direction.

The review of these first two tails and their guards is recorded in `SOURCE_REVIEW.json`. The final combined receipt is `RECURRENCE_PREFLIGHT.json`.

## Minimum-cover recurrence

The third source block contains seven theorems. A one-vertex graph has chromatic number one. Induction using the full-neighborhood extension and relabeling onto a standard finite vertex type therefore gives a triangle-free witness at every positive chromatic number. Both the set of candidate orders and the set of combined base costs are inhabited when the recurrence uses their natural-number infima.

For the forward inequality, choose the base attaining the minimum of order plus its own cover cost. Extending it through a cover of minimum size gives a graph of the required successor chromatic number and the stated order. For the reverse, choose a minimum-order graph of successor chromatic number. Its chromatic number bounds its order from below, so it has a vertex. At that vertex, the compiled decomposition gives a triangle-free base of the correct chromatic number and the canonical clone family covers its colorings. The base and clones partition every vertex except the apex. After transporting an attained cover of the base onto a standard finite vertex type, its cost bounds the candidate infimum from above. This proves the reverse inequality and the equality for every base chromatic number at least two.

An exhaustive ordinary computation over all labeled simple graphs through order five checks the first eligible index. The two-vertex edge has cover cost two, the least base-order-plus-cost at chromatic number two is four, and the least triangle-free order at chromatic number three is five. At the excluded base chromatic number one the same expression gives three, whereas two vertices suffice for chromatic number two. The counts and witnesses appear in `RECURRENCE_ENDPOINTS.json`.

The final source preserves the nineteen earlier theorem statements and proofs byte for byte, and the final guard preserves all nineteen earlier guards. Both append the three new blocks in the same order. The unchanged owner source-policy and assembly checks accepted the two complete files and generated forty-four named audit directives for the twenty-two additions. Actual compiler and axiom reports remain outstanding. Each guard independently states its theorem, and the last guard writes out both minimum sets.
