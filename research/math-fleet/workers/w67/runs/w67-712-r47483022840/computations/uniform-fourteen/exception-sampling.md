# Sampling consequence of the blank graph bound

In any tetrahedron-free template on n colours, let M count blank pairs and let H count missing ordinary triples whose orientation has no fork. For every integer 4≤k≤n,

`M·binom(k,2)/binom(n,2) ≤ k + (k−2)·H·binom(k,3)/binom(n,3).`

To see this, take any k-set S. Delete one chosen vertex from each exceptional triple present in S, retaining each chosen vertex in the deletion set only once. Denote the number removed by ℓ; it is at most the number H(S) of exceptional triples in S. The clean remaining set has at most k−ℓ blank edges by the fork-covered pseudoforest theorem. Deletions remove at most ℓ(k−1) blank edges. Hence M(S)≤k+(k−2)ℓ≤k+(k−2)H(S). Averaging over all k-sets yields the formula since each pair and each triple is sampled with its exact hypergeometric probability.

For a sequence with limiting blank-pair density δ and limiting exceptional-triple density η this gives η≥(δ·binom(k,2)−k)/((k−2)·binom(k,3)) for every fixed k≥4. In particular, vanishing exceptional-triple density forces vanishing blank-pair density by taking arbitrary fixed k and then letting k grow. When both limits exist and η=0, convexity of the outdegree fork count gives limiting ordinary edge density at most 1/4. Indeed oriented pairs then occupy a 1−o(1) fraction of all pairs, so the mean outdegree is (1/2+o(1))n and Σ binom(d,2)≥(1/8+o(1))n³. This applies to the stated restricted regime.
