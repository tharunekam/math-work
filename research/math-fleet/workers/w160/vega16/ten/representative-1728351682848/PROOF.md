# A sparse half in the 16-edge ten-class representative

Let $H$ be the graph numbered 1728351682848 in the frozen Vega ten-class list. For every assignment of nonnegative real weights totaling one for which each independent set has weight at most $2/5$, there exists a vector of nonnegative vertex masses, bounded by those weights and totaling $1/2$, whose ordered-edge quadratic cost is at most $1/25$. For the usual unordered-edge cost the bound is $1/50$. The previous enumeration lists 50 instances of this graph type. This packet proves the representative statement subject to the recorded 992-cell result and the exact geometric partition for the other representative.

## Relabeling and transfer

Send the ten vertices of $H$, in order, to $2,1,0,3,4,7,5,6,8,9$. Its 16 edges become exactly those of the 17-edge graph 735071281600, denoted by $G$, except for edge $\{2,7\}$. Every weighting under consideration belongs to the heavy polytope for $G$, because every independent set in $G$ remains independent in $H$. Enumerating all subsets also gives the two extra maximal-set inequalities specified by masks 142 and 396. The ordered-edge energy for $H$ is at most the energy for $G$ for every nonnegative feasible half.

The immutable ledger at 1cec9c47185b131453d91ff6b15f14e6d6d5f02b establishes a sparse half throughout 992 of the 1,006 original closed simplices for $G$. Use its four graph automorphisms. If any one image of a weighting is in a certified simplex, pull its feasible half back by the same permutation and use edge deletion.

## Six direct simplices and the geometric exclusion

For an interior weighting with all four images in the remaining fourteen open simplices, the source either belongs to 289, 338, 508, 531, 617 or 648, or would produce one of $8\cdot14^3=21952$ impossible image-label tuples. For each impossible tuple, the included verifier checks a positive integral combination of strictly positive oriented-facet functions that is nonpositive on all ten vertices of its proposed source. There are 21,290 single-image exclusions, 496 using several images, and 166 using the two extra heavy constraints as well. The full-dimensional heavy interior exists: the positive normalization vector in cuts.json is strictly positive on all its defining inequalities. The finitely many supporting hyperplanes can therefore be avoided densely within this polytope.

The six direct trees use the exact 16-edge cost. Across their 483 terminal leaves, the independent verifier checks every feasible vertex half, all 5,364 integer-weighted policies, and 26,565 polarized quadratic bounds. On each leaf a convex combination of its ten vertex weights yields the same convex combination of their proposed halves for each policy. The checked inequalities bound the average policy energy throughout the leaf, hence some feasible policy achieves the bound. The data retain each preceding certified subtree exactly. For 289, a single new certificate treats its entire simplex.

The sparse-half property is closed on the finite-dimensional normalized weight domain. For a convergent sequence of feasible weights, choose feasible halves and take a convergent subsequence in the compact unit cube. The coordinate bounds, total mass and energy inequalities pass to the limit. This extends the preceding dense-interior argument to every boundary weighting.

Run `node verify.mjs` in a clone with the immutable objects listed in result.json. The verifier recomputes 100,600 facet orientations, all geometric exclusions, the exact independent-set comparison, every source hash and all six complete direct trees. The registered sixteen-vertex statement and the remaining 17-edge representative cells are separate obligations.
