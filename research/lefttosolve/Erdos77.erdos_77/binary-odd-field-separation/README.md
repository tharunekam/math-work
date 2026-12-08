# Exponential-order Ramsey graphs with logarithmic binary rank and linear rank over every other field

## Main result

For every function ω(k) tending to infinity there exist ordinary (k,k)-avoiding graphs of order (1−o(1))(k/e)2^(k/2) whose zero-diagonal binary adjacency rank is at most k·ω(k), while **every** arbitrary-diagonal fit in **every** odd or zero characteristic has rank (1−o(1))n. For fixed γ<1 one may instead require at least γn and keep binary rank Oγ(k). The registered diagonal Ramsey limiting value remains open.

The two-key construction proves this result at the full classical first-moment order, including the polynomial prefactor. It combines an exact signed rectangle factorization, the small-block Walsh rank theorem, and a collision estimate using partitions of the selected row and column positions. The simpler original construction below keeps the explicit binary bound 2k and certifies a smaller fixed odd-field rank fraction through one cut. [Full proof](two-key-full-order.md) · [Tensor rank input](tensor-lift.md) · [Exact key and rank checks](two-key-audit.json).

## The original single-cut argument

There exist graphs avoiding both a clique and an independent set of order k, on

    n = (1−o(1)) · (k/e) 2^(k/2)

vertices, whose ordinary zero-diagonal adjacency matrix has rank at most 2k over the binary field. For the same graph, *every* fit over *every* field of characteristic different from two, with arbitrary diagonal, has rank at least [(1−exp(−1))/2−o(1)] n. The latter lower bound already holds on a disjoint rectangular off-diagonal submatrix. The order approaches the classical lower-bound scale; it need not be the absolute maximum R(k,k)−1. The Ramsey limiting value remains open.

The binary vector construction is due to Pudlák, Rödl and Savický (1988). Conlon and Ferber explicitly credit this prior result in the concluding remark of their multicolor Ramsey paper. Our purpose is to impose the *simultaneous* odd-field rank conclusion on the sampled graph and track a finite alteration bound. We use independent labels with replacement; the graph is defined on their vertex indices even when labels repeat.

## The two monochromatic Gram probabilities

Write W=F₂^(2m) with the standard nondegenerate alternating form B, and draw each vertex label independently and uniformly from W. The adjacency of two distinct vertices is B(x,y), and the diagonal is already zero. The binary adjacency factors as X J Xᵀ, so its rank is at most 2m even after vertex deletions. Put K=k(k−1)/2. A k-tuple is red monochromatic if its Gram form is the alternating matrix with every off-diagonal entry one. That target form has rank 2a=2 floor(k/2). By an invertible change of basis of the k input vectors, its nonsingular part is a sum of a hyperbolic planes. Uniform independent labels stay uniform after this change. If m<a the event is impossible. Otherwise at stage i=0,...,a−1, the first vector of the next hyperbolic pair has 2^(2m−2i)−1 choices in the complement of the previous planes; the second has 2^(2m−2i−1) choices. If k is odd, the last radical vector has 2^(2m−2a) choices in the final complement. Dividing by 2^(2mk) gives

    P(red) = 2^(−K) product_{i=0}^{a−1}(1−2^(−2(m−i))) ≤ 2^(−K).

A blue tuple spans a totally isotropic space. For m≤k there are exactly product_{j=1}^m(2^j+1) maximal isotropic m-spaces. One way to count them is to count ordered isotropic bases by the choices 2^(2m−i)−2^i, i=0,...,m−1, then divide by the number of ordered bases of F₂^m. Every isotropic subspace extends to one of these maximal spaces. A given one contains all k independent samples with probability 2^(−mk). Hence

    P(blue) ≤ [product_{j=1}^m(1+2^(−j))] · 2^[−K + binom(k−m,2)]
            ≤ exp(1) · 2^[−K + binom(k−m,2)].

For m≥k use the projection W=W₀⊥W₁ with W₀ of dimension 2k. Equivalently, count all isotropic spans of dimension d≤k directly: multiply the number of such d-spaces by product_{i=0}^{d−1}(2^k−2^i), the number of surjections F₂^k→F₂^d, then divide by 2^(2mk). An upper bound for the resulting d-term is

    [product_{i=1}^∞(1−2^(−i))]^(−1)
       · 2^[−K − j(2m−2k) − (3j²+j)/2],     j=k−d.

This follows by discarding numerators (1−2^(−i)) and expanding the displayed basis counts. The sum over j is bounded by an absolute constant times 2^(−K). In particular there is an absolute constant C such that P(red or blue) ≤ C·2^[−K+binom((k−m)_+,2)] in all dimensions. The case m=k also follows from the simpler generator count.

## Vertex alteration

It suffices to take m=k. Start with n₀=floor((k/e)2^(k/2)) independently labelled vertices. The expected number of monochromatic k-sets is at most C binom(n₀,k) 2^(−K). Dividing by n₀ and using k!~sqrt(2πk)(k/e)^k gives O(k^(−3/2)). By Markov, with probability 1−o(1) there are o(n₀) bad sets. Delete at most one vertex from each bad set. Every remaining k-set was already present before deletion, so the graph now has the required avoidance. Any previous disjoint rank minor loses at most the number of deleted rows and columns; thus an o(n₀)-vertex deletion preserves its linear lower bound.

More generally, for 1≤m≤k multiply n₀ by 2^[−binom(k−m,2)/(k−1)] before rounding. The same calculation applies and gives binary rank ≤2m. If m/k→θ∈(0,1], the exponential base of the order is at least 2^[1/2−(1−θ)²/2]. If k−m=o(sqrt k), the displayed polynomial-prefactor order for m=k is preserved to relative error o(1). These are achievable bounds for this sampling and alteration method. We make no assertion about the maximum order at a given rank.

## Full row span and transitivity over the other fields

Partition the n₀ vertices before exposure into two disjoint labelled halves. Let t=floor(n₀/2). Take t of the first labels X and t independent second labels Y. Repetition among the X labels has probability at most binom(t,2)/2^(2m), which tends to zero for m=k. More generally it tends to zero throughout the fixed θ range above, since twice the order exponent is 2θ−θ²<2θ. Condition on distinct X. Fix any field F of characteristic different from two. For every y∈W define the column v_y=((−1)^{B(x,y)}) indexed by x∈X with entries in F.

The full t-by-|W| character table satisfies H Hᵀ=|W| I_t: two distinct characters cancel in pairs and each squared character is one. Because |W| is a power of two, the full column space is F^t. Choose a basis of t such columns. For each g∈W the translation y↦y+g acts on columns by an invertible diagonal sign matrix. Thus every translate of the chosen basis is again a basis. If a subspace U⊆F^t has dimension d then its intersection with every translated basis has at most d members. Average over g to conclude

    Pr_{y uniform in W}[v_y∈U] ≤ d/t.

In particular, when d is the dimension spanned by previously sampled Y-columns, the next independent label increases the rank with conditional probability at least 1−d/t. The expected deficiency after t columns is at most t(1−1/t)^t≤t/e by iterating the recurrence. The sampled rank is a function of t independent labels with change at most one when a single label changes. McDiarmid's bounded-differences inequality therefore gives, for any ε>0, failure probability at most exp(−2ε²t) for rank≥(1−1/e−ε)t. The constants and this probability are uniform in F, with X fixed.

## Simultaneous characteristic control

Take ε=t^(−1/8). Use the preceding bound for the rational field and for each odd prime p≤exp(sqrt t). There are at most exp(sqrt t) such integers, and exp(sqrt t−2t^(3/4)) tends to zero. With probability 1−o(1), all of these fields give the asserted rank on the same sampled rectangular table. On this event select a d-by-d nonsingular integer minor D over the rationals with d≥(1−1/e−ε)t. Hadamard gives |det D|≤d^(d/2). For every larger prime p, if the reduced D has rank b, p^(d−b) divides det D by the elementary determinant-divisibility lemma credited to Wilson. Consequently d−b ≤ (d log d)/(2 sqrt t)=o(t), simultaneously for *all* these p. Extension fields have the same rank as their prime fields by the minor criterion. For characteristic zero the rational minor likewise remains nonzero.

On the disjoint cut, H=J−2A for the integer adjacency block A. Hence rank(A)≥rank(H)−1 in each of these fields. Every fitting matrix agrees with A on the entire cut, independent of its diagonal. Intersecting the two events of probability tending to one (few bad k-sets and the uniform rank bound), and then deleting o(n₀) vertices as above, proves the assertion.

## Sources

- P. Pudlák, V. Rödl and P. Savický, *Graph complexity*, Acta Informatica 25 (1988), 515–535, Theorem 4.4 and Corollary 5.4. [Author’s copy](https://users.math.cas.cz/~pudlak/graph-complexity.pdf).
- D. Conlon and A. Ferber, *Lower bounds for multicolor Ramsey numbers*, concluding remark. [Paper](https://arxiv.org/abs/2009.10458).
- *Ramsey numbers and extremal structures in polar spaces*, Proposition 5.1, uses generator counting for partial m-ovoids. [Paper](https://arxiv.org/abs/2406.03043).
- C. McDiarmid, *On the method of bounded differences* (1989). The concentration step applies to the sampled rank itself, for each fixed characteristic.
- R. M. Wilson's determinant divisibility lemma and its application over every characteristic are also detailed in the [joint-minor proof](https://github.com/tharunekam/math-work/pull/501).

## Induced patterns in the same graphs

The same all-field rank-separated Ramsey avoiders admit a distribution with each labeled $k$-vertex pattern of probability at most $(1+o(1))2^{-\binom k2}$. A single such graph has vanishing chi-square divergence from the independent fair-edge law on uniformly sampled ordered $\lfloor3k/4\rfloor$-tuples. The overlap proof and the finite character, XOR and collision-exponent checks are in [two-key-local-statistics.md](two-key-local-statistics.md) and [local-statistics-audit.json](local-statistics-audit.json).

A sharper exposure gives a single graph with chi-square divergence tending to zero at the **full forbidden order $k$**. The prescribed graph can have both forbidden densities exactly zero, binary rank $k\omega(k)$ or less, and all other-characteristic fitting ranks $(1-o(1))n$. See [full-order-local-law.md](full-order-local-law.md) and the [conditional key-array checks](anchor-statistics-audit.json).

For any positive $u(k)=o(k)$ the deterministic graph can even attain both total variation and chi-square error at most $e^{-u(k)}$ at the forbidden order. An explicit factor $e^{-(2u(k)+\sqrt{k})/k}=1-o(1)$ in the initial graph order pays for the remaining vertex deletions. [Quantitative local law](quantitative-local-law.md). The native finite source [RamseyPatternCounts.lean](RamseyPatternCounts.lean) expresses exact collision counts by the squared sizes of pattern classes and proves monotonicity under sample deletion.

A rank-$o(k)$ matrix over any field makes errors on at least $(1/2-o(1))$ of all pairs of the same graph. At the other extreme a single symmetric integral factorization of width $n^{o(1)}$ achieves error at most $e^{-u(k)}$ simultaneously after every field reduction. The sampling-density proof also gives a hereditary bound at size $n^a$ when $H_2(\delta)<a$. [Global rigidity and common integral upper bound](rank-approximation-profile.md) · [Hereditary induced and rectangular bounds](hereditary-local-law.md) · [Finite interpolation checks](rank-profile-audit.json).
