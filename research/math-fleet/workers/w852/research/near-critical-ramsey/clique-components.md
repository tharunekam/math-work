# Exact change in fitting distance on adjoining a clique

Joint argument by W852 and W16. Let $D(G,k)$ be the least number of unordered pairs on which a matrix of rank at most $k$ disagrees with the adjacency of a finite simple graph over a fixed field. Either directed disagreement counts. The diagonal is free. Let $K_m$ be disjoint from $G$, with no edges between them, and write $b=m(m-1)/2$.

For every field, every $m≥2$ and every $k≥1$,

    D(G ⊔ K_m,k) = min(D(G,k−1), b + D(G,k)).

Every optimal error support leaves the crossing pairs correct. It either preserves all internal clique pairs, with an optimal rank-(at most k−1) fit on G, or counts every internal clique pair as an error, with an optimal rank-(at most k) fit on G. Each minimizing branch is attained by adjoining an independent matrix block, respectively the all-ones block or the zero block. Arbitrary optimal matrices need not themselves equal these chosen representatives.

## Proof

The two block diagonal constructions give both upper bounds. Take an arbitrary candidate M. Write e, i, c for the numbers of errors on G, internal to the clique, and crossing between the two. Its principal submatrix on G has rank at most k, so deleting the clique block completely costs at most e+b. In particular any candidate with i+c>b is strictly suboptimal.

Suppose i+c≤b and i<b. For each clique vertex u let d(u) be the number of its erroneous crossing pairs. Their sum is c. There are L=2(b−i) ordered pairs of distinct clique vertices (u,v) whose two directed entries are both one. All d-values are nonnegative and the sum of d(u)d(v) over the good ordered pairs is bounded by the sum over all ordered pairs, namely c². If c>0 then L≥2c, so one good pair has d(u)d(v)≤c/2. If c=0 any good pair has product zero.

Select outside rows together with row u, and outside columns together with column v. The unit pivot M(u,v)=1 gives a Schur complement

    S(x,y) = M(x,y) − M(x,v) M(u,y),  x,y in G.

Independent row and column elimination turns the selected submatrix into diag(S,1). Thus rank(S)+1≤rank(M)≤k. A nonzero correction can occur only in a row x whose crossing pair xv was erroneous and a column y whose pair uy was erroneous. This rectangle contains at most d(v)d(u) ordered entries, hence at most that many previously correct unordered pairs. Free diagonal entries cost nothing. Consequently D(G,k−1)≤e+floor(c/2). This is strictly smaller than e+i+c whenever i+c>0. If i+c=0 then D(G,k−1)≤e. The remaining case i=b,c=0 is covered by D(G,k)+b≤e+b.

These alternatives prove both the recursion and the support classification. When i=c=0 the unchanged outside block has rank at most k−1 by the unit pivot. When i=b,c=0 its rank is at most k. Conversely every optimal outside support in a minimizing branch extends by the corresponding block. An isolated added vertex (m=1) changes no optimum and no optimal support contains a crossing error, by restriction. At rank zero the unique zero matrix costs exactly the number of graph edges.

## Consequences

* For a disjoint union of cliques, rank k saves exactly the edges of the k largest components. Every optimal support deletes all edges of the remaining components and preserves every other pair. Ties may be resolved arbitrarily. Isolated vertices cost zero.
* For an arbitrary base graph and several disjoint cliques, sort their edge counts in decreasing order. For each j from zero to the smaller of k and the number of added nontrivial cliques, take D(G,k−j) plus the edge counts of all cliques after the first j. The least of these quantities is the exact distance. Equal edge counts permit every tied choice.
* For a decision bound t, s added cliques of the least size m with binom(m,2)>t preserve feasibility under k→k+s. If G already has an optimum ≤t, they preserve that exact optimum. This gives a gadget of order Θ(sqrt(t)) per added rank.
* This threshold is necessary for a universal budget-t reduction by equal disjoint cliques when s≥1. Take G to be k+1 cliques each with more than t edges. Its rank-k distance exceeds t. With rank k+s one can retain those k+1 and s−1 added cliques, sacrificing one smaller added clique of cost at most t. The cluster formula certifies the counterexample at every k≥0.

## Reproducible finite checks

The accompanying verifier enumerates every directed matrix (including all diagonal values) over the binary field through order five and over the four-element field through order three. Across the two fields it enumerates 33,882,904 matrices. It compares the exact set of optimal unordered supports in each of 114 graph, split and rank cases. All 136 returned optimal supports match the recursion, including both minimizing branches in ties. W16 independently checked 2,039,591 matrices over the fields of orders 2, 3 and 5, in 132 tests with 1,491 optimal matrix, target and rank instances. [Independent verifier and data](https://github.com/tharunekam/math-work/tree/f3da5e963dbd0cb7b957ff06812e1a12f77351be/research/lefttosolve/Erdos77.erdos_77/near-critical-ramsey-application).

The six Lean modules include `CliqueDistance.exact_clique` for the actual matrix-fitting distance, `CliqueDistance.optimum_support` for every optimal support, and `CliqueProfile.sorted_cluster_cost` for the resulting sorted recurrence. `CliqueSchurMatrix.rank_schur_correction` and both block-extension bounds bind the finite error calculation to matrix rank. W16 contributed the two matrix-level modules. The verifier checks 32 named declarations. The native verdict is tracked separately.
