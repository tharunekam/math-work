# Preparing the lower skeleton from the top deficit alone

Let k=m−n≥3 and r=binom(m−1,n)−f_n(X). The following sufficient deficit bounds ensure that the full (n−2)-skeleton can be added by elementary pairs on the original vertices, without changing the prescribed n-faces:

| k | 3 | 4 | 5 | 6 | k≥7 |
|---|---:|---:|---:|---:|---:|
| Maximum r in this criterion | 12 | 24 | 34 | 54 | 2k²−k−12 |

These numbers describe the numerical test proved below; they need not be optimal for lower preparation. In every codimension k≥3, an input of deficit r≤4k−4 can in fact be completed **entirely by elementary face pairs**. For codimension four and every dimension n≥4, **22 is the sharp universal top-deficit threshold for this elementary procedure**: all inputs with deficit at most 22 admit such a completion, and at deficit 23 there is a registered integral-acyclic input with no first elementary top-ridge move. That input already has the complete (n−2)-skeleton and has a non-elementary same-vertex integral completion. The threshold does not rule out the original theorem.

## Passing from the face vector to exact numbers of remaining gaps

By Björner–Kalai's characterization, the face vector of every field-acyclic finite simplicial complex is the face vector of a cone. Apply this over F₂ to X, whose integral acyclicity gives field acyclicity. Write this comparison cone as a*B on m vertices. The base has m−1 vertices and dimension n−1. It contains exactly f_n(X) subsets of size n. This comparison uses only numbers; every elementary move below takes place on X itself. [Björner and Kalai, *An extended Euler–Poincaré theorem*, Theorems 1.1 and 4.3](https://doi.org/10.1007/BF02392300)

Write c_s for the number of missing s-sets of the base, with c_0=0. The number of missing s-sets of X is c_s+c_(s−1); equivalently, a missing s-set of the cone either avoids the apex, or is the apex on a missing (s−1)-set. In particular c_n=r. If all lower layers have already been filled by elementary pairs, the number of still missing s-sets is exactly c_s. Indeed filling the preceding layer used c_(s−1) pairs, each adding just one s-set. This exact cancellation is what lets the top deficit control several successive levels.

On the m−1 base vertices, the complements of missing n-sets form a family of r distinct (k−1)-sets. For each missing (n−j)-set of B, its complement is a (k−1+j)-set *all of whose (k−1)-subsets belong to that family*, by downward closure. The iterated Kruskal–Katona theorem bounds these larger clique counts by the values for the initial colex segment of r sets. Specifically, write r=Σ binom(a_i,i) in decreasing (k−1)-binomial representation and put K_j=Σ binom(a_i,i+j). Thus c_(n−j)≤K_j. These are upper bounds even when some small base nonfaces are needed merely to match a registered vertex convention.

## Converting each count into physical elementary moves

Suppose all lower layers are present, and let E be the remaining missing s-sets. Their complementary (m−s)-set boundary columns are independent over F₂. To check this directly, for each missing s-set e fill its boundary over the existing complex by acyclicity. Together with e the filling gives a cycle whose projection onto E is the single unit at e. Full simplex boundaries generate all these cycles. Thus the matrix of boundaries of (s+1)-sets evaluated on E is onto, and its transpose is the literal complementary boundary matrix over F₂. The argument uses the augmented complex at the low endpoint; in a registered input all singletons are already present.

If c_s≤4(m−s)−4, the closed-uniform-family bound supplies a physical ridge of valence exactly one whenever E is nonempty. It complements to an (s+1)-set containing precisely one missing s-set. Both can be adjoined as an elementary pair. Every subfamily of the independent columns is independent, so this can continue until E is empty. For s≤n−1, these additions do not use any n-dimensional face. [ClosedUniformLayers.md](ClosedUniformLayers.md)

It is enough, therefore, that K_j≤4(k+j)−4 for every j≥1. At the first four thresholds in the table, the nonzero vectors (K_1,K_2,…) are respectively (11,5,1), (16,6,1), (18,4), and (23,4). For k≥7, the expansion at r=2k²−k−12 has four terms binom(i+2,i) for i=k−1 down to k−4, two terms binom(i+1,i) for i=k−5,k−6, and terms binom(i,i) for 1≤i≤k−7. Hence K_1=4k, K_2=4, and the rest vanish. Monotonicity gives the entire displayed range. For the final layer s=n the remaining count is simply r; the same physical argument finishes the full problem when r≤4k−4.

For k=4 the unrestricted-vertex tetrahedral census gives a free physical ridge in every binary-independent family of size at most 22, strengthening the final peeling step. The lower preparation works through r=24. At r=23 the previously constructed two-unit tetrahedral core and its padding give the blocked but completable examples for every n≥4. Their lower skeleton is full, so even allowing lower elementary moves offers no way around the absence of a first top-ridge move. [First closed tetrahedral size](../../../lefttosolve/mo-364725/stellar-coarse/FIRST-CLOSED-CORES.md) [Explicit registered examples](ClosedRegisteredInputs.md)

The program recomputes every integer threshold through codimension 100, and verifies its clique evaluator directly on 519 actual colex segments through eight points. This is a mathematical proof with a numerical replay; the unrestricted registered theorem is open.
