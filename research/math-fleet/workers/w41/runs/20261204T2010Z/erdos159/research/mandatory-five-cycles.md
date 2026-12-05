# Five-cycles in a minimum-order counterexample

Let G be triangle-free and C4-free with independence number a. At a vertex v of degree d, the open neighborhoods of its neighbors, with v erased, form d disjoint independent branches. Two vertices from different branches are adjacent exactly when this edge completes a unique five-cycle through v. If M is the total branch size and P(v) the number of these five-cycles, the graph on this sphere has M vertices and P(v) edges. The center v is anticomplete to it. Thus its independence number is at most a−1.

For a>1 the independent-set bound from a random ordering and Cauchy–Schwarz gives
`M² ≤ (a−1)(M+2P(v))`. Indeed the expected number of vertices preceding all their neighbors is the sum of the reciprocals of one plus their degrees. Such vertices are independent. Cauchy–Schwarz bounds this sum below by M²/(M+2P(v)) when M>0.

If δ is minimum degree, M≥d(δ−1). In a minimum-order counterexample to |V(G)|≤C a^p inside this hereditary triangle-free C4-free class, deleting a vertex and its neighbors shows δ+1≥|V(G)|−C(a−1)^p>C a^(p−1) when a≥1 and p≥1. For any fixed p>3/2 and sufficiently large a this yields M≥2(a−1) at every vertex. Consequently

`P(v) ≥ M²/[4(a−1)] ≥ d(v)²(δ−1)²/[4(a−1)]`.

Summing over vertices divides by five to count each cycle once. The accompanying branch calculation improves the pointwise estimate by including the degree variance among v's neighbors. Its pair and triple restrictions also apply in a general triangle-free C4-free graph.

## A conditional power saving and the cycle-free case

Fix K≥0 and 0≤η<1. Suppose that every nonempty induced subgraph contains a vertex v of minimum degree δ for which P(v)≤K δ^(2+η), counted inside that subgraph. For δ≥2, its sphere has M≥δ(δ−1)≥δ²/2. The function s²/(s+2K δ^(2+η)) is increasing for s>0. Hence the induced subgraph's independence number, which is at most a, satisfies

`a ≥ δ^(2−η)/(2+8K)`.

Deleting a minimum-degree vertex and all its remaining neighbors, then repeating, picks an independent set of at most a vertices. Each step costs at most 2+((2+8K)a)^(1/(2−η)) vertices, including δ≤1. This proves a bound of order a^(1+1/(2−η)). The exponent is less than two. A proof that the displayed local cycle cap holds throughout an appropriate hard class would still be needed to apply it to the Ramsey conjecture.

When five-cycles are absent the sphere itself is independent. In every nonempty induced subgraph, δ(δ−1)≤a. This gives an integer degree bound δ≤floor(sqrt(a))+1. The same greedy deletion gives |V(G)|≤a(floor(sqrt(a))+2), and in particular |V(G)|²≤9a³, including order zero. The three new Lean sources formalize the geometric, cardinality, and greedy arguments for this restricted class. Their kernel verification is tracked separately in the worker state.

## Canonical reduction sources

The canonical R2 reduction permits passing to triangle-free C4-free graphs before making this analysis. The proposed dense-core reduction in repository PR 138081 already discusses padding by a high-degree star. Its proof addresses a condition on the minimum degree within a subset. The normalization packet checks the transformation on the two actual R2 degree predicates.

- https://github.com/lefttosolve2/open-math-agents/blob/f7111b7ef88d2c8ccfa04cbd4984d9d42d421939/reductions/Erdos159.erdos_159.R2.lean
- https://github.com/lefttosolve2/open-math-agents/pull/138081/files
