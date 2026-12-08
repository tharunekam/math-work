# A precision transition at first-moment Ramsey order

For a graph G, let r_h(G) be the minimum rational rank of an integer matrix C (possibly directed, arbitrary diagonal) whose entries in both off-diagonal orientations are congruent to adjacency modulo 2^h. All rank budgets below allow that free diagonal. Exact integer agreement on the off-diagonal is the strongest requirement, while h=1 records binary fitting rank (the symmetric lifting argument proves equality).

For any prescribed positive integer sequence h₋(k)=o(k) and any ω(k)→∞, there exist (k,k)-avoiders G_k on n=(1−o(1))(k/e)2^{k/2} vertices with binary rank at most kω(k), having both properties:

* Uniformly for 1≤h≤h₋(k), r_h(G_k)≤n^{o(1)}.
* For every h≥1, simultaneously, r_h(G_k)≥(1−o(1))n−(1+o(1))nk/(4h). Thus at h/k→∞ the rank is (1−o(1))n, and at h/k→c>1/4 its lower limiting fraction is at least 1−1/(4c).

At any fixed target fraction below one the graph's binary rank may instead be bounded by C_γ k, with high-precision lower bound γn−(1+o(1))nk/(4h), for every such h. The graphs need not have the maximum Ramsey-critical order. The lower construction is the [full-order two-key Ramsey graph](https://github.com/tharunekam/math-work/pull/510), including the classical symplectic graph model of Pudlák, Rödl and Savický, finite first-moment alteration, and the connector rank estimates established there. The new point is the scale of a *single prime's powers* with arbitrary lift diagonals. The old distinction between characteristic two and characteristic zero alone does not give this quantitative modulus.

## A fixed determinant controls arbitrary-diagonal congruences

If a nonsingular m×m integer matrix K has |det K|=D and an integer C is congruent to K entrywise modulo 2^h, then
$$ h(m-\operatorname{rank}_{\mathbb Q} C)\le v_2(D). $$
Indeed the number of Smith factors divisible by 2^h is at most v₂(D)/h. The modular image needs one generator for each other factor, and an integer rank-t lift supplies at most t generators. The inequality therefore also holds for any selected nonsingular square submatrix of a rectangular constraint. It applies to a different K for each choice of the free diagonal as long as the same D bound holds.

In the two-key construction take b layers of size t=q² initially (n₀=bt). All nonconsecutive layer pairs together give an integer Boolean matrix L of rational rank at most b²(Q²+1), with Q≈q/(log₂k)²; this follows from their key factorization and splitting the two orientations. Every consecutive Boolean connector has rational rank at least (1−2η)t−1 in the joint good event of that proof. Choose once a nonzero square minor K_i of order m_i≥(1−2η)t−1 in each consecutive connector. Each consists entirely of actual 0/1 entries.

For an arbitrary candidate integer lift C, take the true adjacency graph with C's diagonal, subtract L, and select the shifted path submatrix: rows from layers 2,…,b, columns from 1,…,b−1, keeping the appropriate row and column subsets of the chosen connector minors. These subsets may overlap in a layer across the two roles, so free diagonal entries do occur *above* the shifted block diagonal. All entries below it are zero, and the diagonal blocks are exactly the K_i. Consequently this m×m integer matrix, m=∑m_i, has nonzero determinant of absolute value ∏_i |det K_i|, independent of every free diagonal and every entry above the blocks. The same submatrix of C−L is congruent to it. Hadamard bounds each connector determinant by m_i^{m_i/2}≤t^{m_i/2}, so
$$ \operatorname{rank}_{\mathbb Q} C\ \ge\ m-\frac {m\log_2 t}{2h}-b^2(Q^2+1). $$
There is no determinant bound on C itself in this argument. It suffices to bound the canonical connector determinants. In particular arbitrarily large diagonal lifts cannot defeat the estimate.

If the alteration deletes u=o(n₀) vertices, extend any candidate on the survivors by filling the removed rows and columns with the true graph entries. The extension is still a lift on the original vertices and increases rational rank by at most 2u. For fixed b,η this proves a lower bound of (1−1/b)(1−2η)n−o(n)−n log₂(t)/(2h)(1+o(1)). We used m≤n₀ in the loss term, independently of h. Since log₂(t)≤log₂(n₀)=k/2+O(log k), we obtain the asserted uniform loss constant for all h simultaneously.

## Small precisions and the common graph

The sharp [modular lifting theorem](sharp-modular-lift.md) gives r_h(G)≤W(D,h)=∑_{i=1}^{min(h,D)}binom(D,i) for D the binary adjacency rank. At every fixed construction stage b,η, the old rank proof gives D≤C_{b,η}k. If h≤h₋(k)=o(k), then log(W+1)=o(k), by the binomial entropy bound (use 2^D when D≤2h). Because log n is proportional to k, all these low-precision upper bounds are n^{o(1)}. Choose b→∞, η→0 in stages, increasing the k transition thresholds to satisfy the prescribed ω(k), the older order and rank error bounds and the low-precision entropy bound simultaneously. All three estimates are available at each fixed stage; the high-precision lower bound does not use this h₋. This constructs the same graph for every listed conclusion. The threshold quantifier first prescribes h₋(k); no universal speed of convergence for every sublinear sequence is asserted for one choice of the slowly growing construction stages.

## Relation with exact p-adic fitting

For any fixed finite graph and prime p, define r_{p,h} by the same rule modulo p^h. The nondecreasing integer values eventually stabilize and their maximum equals the least rank over ℚₚ of any exact off-diagonal fit whose diagonal lies in ℤₚ. If compatible approximations at every h have rank at most r, their finitely many diagonal entries have a convergent subsequence in compact ℤₚ^n. Off-diagonal entries tend to the prescribed bits. Every (r+1)-minor vanishes in the limit. Conversely an integral-diagonal p-adic fit has all entries integral and its column module over the DVR ℤₚ is free of rank at most r. Reduction at p^h therefore has at most r Smith generators, and its symmetric residue matrix admits a symmetric rank-at-most-r integer lift by the modular lifting theorem. The statement compares integral p-adic diagonals; it needs no assumption that unrestricted p-adic diagonal solutions can be chosen integral.

All construction estimates and their localization at powers of two are paper proofs. The finite precision law and its small matrix checks are independent of the native Lean acceptance status. No evaluation of the unresolved diagonal Ramsey limit follows.
