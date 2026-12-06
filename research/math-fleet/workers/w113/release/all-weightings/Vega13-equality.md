# Equality in the sparse-half bound for Vega13-colourable graphs

Let V be the registered thirteen-vertex Vega graph. Number its vertices 0 through 12. Its unordered edges are

    02 03 13 14 24
    05 08 15 18 26 29 36 39 (4,7) (4,10)
    (5,6) (6,7) (7,8) (8,9) (9,10) (5,10)
    (5,11) (7,11) (9,11) (11,12) (6,12) (8,12) (10,12).

For a finite simple graph G, a probability weighting w assigns nonnegative weights with sum one. A half is a vector s with 0 ≤ s ≤ w and total mass 1/2. Write E_G(s) for the sum of s(u)s(v) over unordered edges and m_G(w) for its minimum. The feasible set is compact.

**Theorem.** Suppose the positive-weight induced subgraph of G admits a graph homomorphism to V. Then m_G(w) ≤ 1/50. Equality holds precisely when its positive-weight vertices can be partitioned into five independent classes A₀,…,A₄, each of weight 1/5, such that every pair in consecutive classes is adjacent and there are no other edges. In particular this holds for every real weighting of V.

## The thirteen-vertex assertion

Among the 8,192 labelled supports of V, the C5 and eight-vertex Andrásfai reductions cover 8,072, including the empty support. On the C5-colourable supports the original sharp five-class inequality gives equality precisely when the five occupied classes have mass 1/5 and consecutive occupied classes are completely joined. If any C5 colour is missing, the image is bipartite. Its heavier side contains an independent half.

The 434 additional supports mapping to the eight-vertex Andrásfai graph F3 do not map into C5. Every F3 colour then has positive mass. Indeed deleting any one F3 colour leaves a graph mapping to C5. Write δ for the minimum of the eight colour masses. The registered four-consecutive-vertex half in F3 has cost at most (2−δ)²/200, strictly below 1/50. An edge-preserving map lifts the half to V by taking the same fraction at every vertex of each occupied colour. Each missing edge can only decrease its cost. The original native F3 inequality and the 27 finite original maps returned zero exit in job 145982563194, run 47618035316.

The remaining 120 supports are exactly the supersets of nineteen nine-vertex supports. Each contains vertex 4. The numerical and exterior reductions prove strictness on every one of them. In low density, perturbing the half w/2 along a positive edge gives cost strictly below the required threshold, including its boundary. An independent set of mass greater than 2/5 yields a strictly cheaper half by the original weighted independence comparison. The boundary mass 2/5 follows by entering the true closed cells from the original 35-part weighting whose largest independent set has mass 12/35. The finite choice of a cell may be fixed along a subsequence. Strictness at the limit follows from the certificate on that closed cell.

An original automorphism orders the exterior weights. The mass of the distinguished core pentagon selects the light or heavy proof tree. Each threshold crown has cost at most 49/2500. All 32 heavy cells were checked against the original source. On the light side, 20 contradiction cells and four crown cells leave eight numerical cells. C01, C05 and C09 close by the original positive products. C13 has a positive residual at all 364 quadratic coefficients. The original hybrid C12 closes at all 6,327 mandatory-support tests, using the exact endpoint policy equations at its exceptional leaf. In C00, C04 and C08 the 14,562 original leaves and 219,082 original policies give 276,678 mandatory-support tests. Exact-support specialization leaves 128 path/support pairs. Fifteen of their 159 possible linear subspaces cannot contain the required support. On the remaining 144 the interpolants give explicitly feasible physical halves of strictly smaller cost. Independent signed-minor enumeration checks 274 quadratic controls and all 310 nonempty ray subsets; 27 vanishing controls occur, and every admissible positive support still has a strictly positive control.

The original-support census gives 324 supports on which equality can occur. Their positive classes lie in the 42 maximal products described by the cyclic registry. The simplex of weightings is continuous even for each fixed support. The equality condition tests the five class masses, in addition to the labelled support.

## Pullback to every finite graph in the stated class

Fix an edge-preserving map f from the positive subgraph of G into V and let a be its vector of fibre masses. For a half t of a, put s(u)=w(u)t(f(u))/a(f(u)) at each positive vertex; use zero at zero-weight vertices. This is feasible and E_G(s) ≤ E_V(t), since the host sums all products across each permitted pair of distinct fibres. In particular, a strict host half gives a strict half in G.

If the host has minimum 1/50, the positive host vertices split into the five complete cyclic classes above. Pull these classes back by f. Each has mass 1/5. All edges of G lie between consecutive classes. For i modulo five let

    Dᵢ = Σ w(u)w(v), over u∈Aᵢ, v∈Aᵢ₊₁ and uv a missing edge.

Take all of Aᵢ, all of Aᵢ₊₃, and one half of every weight in Aᵢ₊₁. This is a half. Among its occupied classes only the pair Aᵢ,Aᵢ₊₁ can contribute edges, so its cost is 1/50 − Dᵢ/2. Consequently

    m_G(w) ≤ 1/50 − (maxᵢ Dᵢ)/2 ≤ 1/50 − (Σᵢ Dᵢ)/10.

Any missing edge with two positive endpoints makes one Dᵢ strictly positive. This proves necessity for arbitrary forward homomorphisms, without requiring injectivity or reverse adjacency.

Conversely, for a complete cyclic blow-up the cost depends only on the five selected class masses. On the constraint that two class masses vary oppositely, their mutual edge contributes a concave quadratic and all remaining terms are affine. Moving to an endpoint of that interval weakly decreases the cost and saturates another class. A minimum therefore has all but at most one class empty or full. With capacities 1/5 and total 1/2 its class masses in tenths are exactly a rotation or permutation of (2,2,1,0,0). For the 30 possible vectors the minimum cyclic adjacent-product sum is 2; ten attain it. Thus the minimum is 2/100. This also proves attainment without any discreteness assumption on w.

## Integral bisections

For every even-order finite graph on n vertices admitting a homomorphism to V there is a vertex set of size n/2 inducing at most floor(n²/50) edges. Equality with the real number n²/50 holds precisely for a complete balanced blow-up of C5.

Use weights 1/n. If a minimum has two fractional vertex selections, move mass from one to the other. The coefficient of the square of the transfer is −1 for an adjacent pair and zero for a nonedge, so the move to one of the two endpoints cannot increase cost. Iterate until at most one fractional vertex remains. The target count n/2 is integral, so that final vertex is also integral. The selected edge count is exactly n² times the weighted cost. In the equality case the five class sizes must equal n/5; in particular 10 divides even n. For n=10k a minimizing bisection takes two nonadjacent whole classes and k vertices from an adjacent third class, for exactly 2k² edges.

## Measurable blow-ups

Let a symmetric measurable graphon W on an atomless probability space take values in [0,1]. Suppose it has a measurable thirteen-colour partition such that it vanishes almost everywhere on each forbidden pair of colours of V, including the diagonal colour pairs. For a measurable set S of measure 1/2 define its unordered energy to be one half of the double integral of W on S×S. There is such an S of energy at most 1/50. The infimum equals 1/50 precisely for a balanced complete five-cycle graphon up to null sets.

Indeed take the colour masses as the host weighting. Atomlessness allows a measurable subset of the required measure inside each colour. The host energy bounds the energy of *any* such choice. When the host is balanced cyclic, pull back its five classes and let Dᵢ be the integral of 1−W over Aᵢ×Aᵢ₊₁. Split Aᵢ₊₁ into two measurable halves. Their missing contributions from all of Aᵢ sum to Dᵢ. Choose the one contributing at least Dᵢ/2 and join it to Aᵢ and Aᵢ₊₃. The same inequality follows. A positive deficit is strict, and if all deficits vanish then W equals one almost everywhere on the five allowed class pairs. The preceding five-mass minimum establishes sufficiency.

## Verification boundaries and immutable sources

The equality proof uses exact finite certificates and the indicated real-variable reductions. The source proofs, native kernel runs, signed checker receipts, and the independent certificate replay each have distinct records. The complete equality classification is a computer-assisted mathematical theorem. The independent standard-library readback in run 47631565112 reproduced the original sources and all 276,678 mandatory-support tests, all 128 exact candidates, and the final 144 physical interpolants. Run 47630315345, job 146021113816, separately accepted the native Lean theorems `Vega13Weighted.sparseHalf`, `Vega13Weighted.allWeights`, and `Vega13Weighted.sparseHalfForEveryMap` with only `Classical.choice`, `Quot.sound`, and `propext`. The weak pentagon-light host theorem has its complete original Lean kernel receipt in run 47513623053, job 145844706118, artifact 15969735350. This work concerns graphs admitting the stated homomorphism into V.

| Evidence | Immutable identifier |
| --- | --- |
| Full support census and F3 incidences | 1406210ce42b58f171b5d7babf3fdd4903523763 |
| Original C5 sharp source, Git blob | e04b70799edaba630c123d45a8c82994805c8fbe |
| F3 positive sparse half and original graph maps, native source | 30768754aebee75e7b26659bcdede7a4fcc88705 |
| Genuine F3 native verdict | d67a82fb77006c25589652b6655036f942e77797 |
| Nineteen minimal supports and 120 literal supersets | f732a6edf632df3842e001241397276c600917f1 |
| Original exterior and independence reductions | 92432f18e11953f4d49a7d7e4a84c4b7bdb3189d |
| Original heavy numerical and crown cells | 5f1ec3ebf334954773865539a8399362eaa41b9e |
| Light C01 and C05 | 2553ab9e4ac38d1c245006234d376d1ea9b27c95 |
| Original light crown inequalities | 64e7cd92a887f273eda65c9cd2403ac73a7fe119 |
| Original hybrid C12 | 6c64b850876c3b6b658b8a5bad5be3639b8534fe |
| C09, C13, and explicit physical strict interpolants | da1cb5be594f3a6ab08fa4ae349f613538d53aab |
| Independent broad source extraction | 0d01094f31ddd9d81cad3d56f340d3cdc678cae5 |
| Independent recovery of all 128 residual branch/mask pairs | 47f113b06c5f47a199596bed0c0244cd18af4dcb |
| Standard-library source-to-certificate replay | 5911a5ffec7a3fc53a7e756d084eedddd1463bf4 |
