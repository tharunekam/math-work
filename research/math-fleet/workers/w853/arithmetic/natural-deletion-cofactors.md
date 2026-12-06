# Natural one-deletion permanent ratios at orders 21–35

For D_ij=|i−j| write P=per D and C_ij for its minor with row i and column j deleted. With a_i the natural scale in units n, the normalized stochastic cofactor is Q_ij=n² C_ij/(P a_i a_j). The transfer counts P and C exactly. Transposition and simultaneous row and column reversal reduce the number of distinct integer transfers. We verify the full Laplace expansion Σ_j|i−j|C_ij=P separately in every row.

The supplied intervals for Q use the natural scale enclosure with relative radius one part per million. The script accepts this enclosure as an input fact; its own checks are integer permanent and Laplace identities. Maxima in the JSON use outward rounding in units of 10⁻⁹, respectively for n|Q−1| and n²|Q_i,j+1−Q_ij|. Over all fifteen orders these are bounded above by 1.856081745 and 8.862790475. Exact first-deletion data can now replace a generic natural cofactor estimate on these orders. This table alone does not prove the comparison against all band permutations.

Reproduce with `node natural-deletion-cofactors.js 21 35` beside path-distance-transfer.js.