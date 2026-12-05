# Exact union optimization by selected witnesses, with common-edge deletion

This strengthens exchange_components.md from necessary conditions to an exact variational formula for the best feasible subgraph contained in the union of two given feasible graphs. It permits arbitrary positive deletion weights. It is not an unrestricted density bound.

Retain its notation C=H∩J, A=H\\J, B=J\\H, U=H∪J. Fix any subset Z⊆C to be deleted, and require all other common edges C\\Z to be retained. Define G_Z by arbitrarily selecting an A/B pair in each full square of U\\Z as before, and including all A and B vertices. Every such square meets both colors, since H and J are feasible. No edges outside U may be added.

**Exact formula.** The maximum size of a square-free graph with these requirements equals

    |U| - |Z| - min_{selected graphs G_Z} nu(G_Z).

More generally if w is a nonnegative edge weight, replace |U|-|Z| by w(U)-w(Z) and nu(G_Z) by its minimum weighted vertex-cover cost (on A∪B). If common-edge deletions are also freely chosen, take the maximum over Z, or equivalently minimize w(Z) plus the minimum weighted vertex-cover cost over Z and all selections. These are finite minima with no assertion of efficient enumeration.

Proof: for each selection, a vertex cover D⊆A∪B hits its selected pair in each full square and hence hits every full square of U\\Z. Deleting D is feasible. Conversely every feasible deletion set D within A∪B must meet every surviving full square. In each such square select one omitted edge of D in its color class and any edge in the other color class. Then D is a vertex cover of the selected graph. Taking minima proves the weighted result; for unit weights König's theorem identifies minimum vertex-cover size with maximum matching size. This proves equality in both directions, not merely the Hall lower bound for a fixed selection. The argument works for any finite forbidden subsets, not just squares.

**Robust common-edge deletion budget.** In the notation of the previous note let d_H,d_J denote the two absolute deficits from the maximum. Every selection G_Z satisfies

    nu(G_Z) >= |B| - d_H - |Z|,
    nu(G_Z) >= |A| - d_J - |Z|.

Indeed |U|-|Z|-nu(G_Z) cannot exceed the unrestricted maximum. In particular for two global optimizers, every deletion of r common edges can destroy at most r of the matching cardinality, even if all full squares hit by those common edges are removed and each surviving square's witness pair is chosen adversarially. This allows the exchanges to tolerate deletion of common edges without charging the potentially much larger number of affected full squares.

For a direct Hall formulation, fix X⊆B and let Y=N_{G_Z}(X)⊆A. The graph obtained from H by deleting Z∪Y and adding X is feasible. Thus |X|-|Y|≤d_H+|Z|. Conversely, if for some X,Y there is a feasible improvement in U\\Z with all B additions in X and all A omissions in Y, select a pair per full square avoiding X×(A\\Y): either choose a B edge outside X, or, if every B edge of the square lies in X, choose an A edge in Y. So arbitrary witness selection is exactly as strong as checking all union exchanges with that fixed common deletion pattern.

The cofinal facet theorem supplies the same bounds after freezing good S, with the absolute facet deficit in each component and the number of deleted common edges charged additively. This is a robust transport statement, not an estimate of the number of empty squares. In particular it gives no bound on the largest exchange component.

## Verification and limitation

The new replay independently enumerates feasible subsets of A∪B, all selected witness graphs for each tested common deletion, and their bipartite matchings. For Q2 it also enumerates weighted vertex covers using explicit positive integer weights. It checks every pair of the 15 feasible Q2 graphs and all their common deletions; on Q3 it checks all maximum pairs and deterministic sampled pairs, all common deletions when there are at most four common edges, otherwise the empty/full/singleton deletions. The exact result is archived in union_variational_replay.json. It includes concrete nonextremal cases where different witness selections give different matching numbers, so the minimum in the variational formula cannot be replaced by an arbitrary selection for general inputs.

The previous exchange component replay found no exact global pair in its Q3/Q4 census with more than one nonempty exchange component. This is an important negative result: independent component mixing can be trivial on actual extremizers, even though its exact structural theorem holds. Further research must find a way to force small components or another normalization. No root solution or new Lean certification is claimed here.
