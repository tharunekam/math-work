# Canonical heterogeneous substitution and finite-arity growth

Write F(K)=R(K+1,K+1)−1 for the actual maximum number of vertices under a bound K on every monochromatic clique order. The graph-theoretic projection below gives an explicit recurrence with several possibly different input scales.

## Substitution into a two-coloured template

Let T be a finite red/blue graph and give vertex i a nonnegative integer k_i. Suppose the sum of these integers over each monochromatic clique of T is at most K. Then

                    F(K) ≥ Σ_i F(k_i).

For each i, choose an actual extremal graph B_i on F(k_i) vertices avoiding a monochromatic K_(k_i+1). Put the different vertex types in their disjoint union; between two different blocks use the colour in T. A red clique C projects onto a red clique of T. Its fiber over i has at most k_i vertices since it is a red clique of B_i. Adding fiber cardinalities bounds |C| by K. The analogous statement for blue follows because graph complementation commutes with this substitution. The combined graph thus supplies the stated number of vertices to the actual extremal problem. Empty blocks are allowed and cause no loss.

In particular, whenever nonnegative real w_i give every monochromatic template clique total weight at most one, every integer K satisfies F(K)≥Σ_i F(⌊K w_i⌋). The rounding is valid even at small scales because Σ_i∈C ⌊K w_i⌋≤K Σ_i∈C w_i≤K. RamseyWeightedSubstitution.lean contains the dependent vertex type, graph complement, and clique/fiber count. RamseyCanonicalSubstitution.lean applies these to the genuine canonical critical graphs and includes the rounded recurrence. These new sources require the indicated native acceptance; the mathematics does not assert convergence of the registered root.

## What the weighted exponent computes for bounded arity

Fix t≥2. Allow a singleton leaf of cost one and zero leaves at cost zero. A parent node may use any red/blue template on at most t children, each already built with a certified natural cap k_i, and may announce any cap K which bounds Σ_i∈C k_i for each monochromatic clique C of that template. The order of a construction is its number of singleton leaves. Let F_t(K) be the greatest such order with certified cap at most K. Every certificate gives a real graph with the asserted cap by the preceding projection. In particular F_t(K)≤F(K), so the maximum exists. For each fixed K≥1, all t≥max(2,F(K)) give F_t(K)=F(K), by using an extremal graph itself as a single template of singleton leaves.

Let P(t) be the one-weight exponent from WeightedDiagonalEquivalence.md. Then the ordinary polynomial growth exponent exists at every fixed t:

           lim_{K→∞} log F_t(K)/log K = P(t).

For the upper bound take any p≥1 satisfying the weighted norm inequality on all templates of order at most t. Induction on the construction yields order≤K^p; apply the inequality at the final node to the normalized numbers k_i/K, treating K=0 separately. Valid powers form a closed upper interval: the feasible normalized weight polytope of each of the finitely many templates is compact, and each finite power sum is continuous in p≥1. Thus the upper bound holds at p=P(t).

For the lower bound, binary monochromatic joins produce at least K vertices at each integer K≥1 by using costs K−1 and 1. This covers P(t)=1. For any 1≤p<P(t), choose a finite normalized weight witness w with Σ_i w_i^p>1. Remove all zeros; at least two weights remain, and their maximum is strictly less than one because every pair is monochromatic. Pick δ>0 with Σ_i ((1−δ)w_i)^p≥1. For all K≥K₀, every child integer k_i=⌊K w_i⌋ satisfies 1≤(1−δ)K w_i≤k_i<K; choose K₀ large enough for the finitely many weights. Select c>0 with F_t(K)≥cK^p for 1≤K<K₀. Strong induction and the actual feasible template give F_t(K)≥Σ_i F_t(k_i)≥c Σ_i k_i^p≥cK^p for every larger K. Let p increase to P(t). This also provides a lower bound for the genuine F(K), although its known growth for unbounded K is exponential.

The certified cap assigned to a child here is shared by its red and blue clique orders. A construction exploiting different red and blue caps is a different class and can be stronger. The earlier two-weight product estimates treat that other setting. At any given t, P(t) can be approximated from finitely many polytopes with rational vertices: the convex power sum attains its maximum at a vertex, and every defining inequality is the incidence vector of an actual monochromatic clique. The degree-gap theorem and inverse Ramsey identities in WeightedDiagonalEquivalence.md show exactly why the second-order field log(t)/P(t)−log log(t) controls the original diagonal growth endpoints. The fixed-t polynomial law does not prove convergence of that varying-t field.
