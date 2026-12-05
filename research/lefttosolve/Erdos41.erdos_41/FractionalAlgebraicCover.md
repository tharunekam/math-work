# Fractional covering numbers for integer prefixes

Let A={a₁<a₂<…} be an infinite subset of the nonnegative integers. Suppose there are δ,c>0 and unbounded N_j with |A∩[0,N_j]|≥cN_j^δ. Fix the extension degree h and degree bound D from BoundedDegreeAlgebraicThreading.md. On a finite prefix P_m={a₁,…,a_m}, call a subset admissible if all its integer points can be assigned injectively modulo q^h−1 to a single degree-D logarithmic algebraic cloud, for some prime power q. The cloud, basis, coefficients and affine output multiplier may be chosen freely for each subset. Admissibility includes every subset of an admissible set.

For any ε>0, there is a prefix P_m and explicit-in-principle nonnegative weights on that prefix summing to one such that **every** admissible subset has total weight below ε. Equivalently, the fractional covering numbers of P_m by these assignments increase without bound. Thus even an arbitrary finite distribution over clouds cannot give every point of arbitrarily long prefixes a uniformly positive chance of coverage. The conclusion allows the number of templates receiving positive probability to grow without any bound.

## Compactness and fractional covers

Form the compact space K of all subsets S of A whose every finite prefix intersection S∩P_m is admissible. It is closed in the countable product {0,1}^A: failure of a single finite prefix condition defines an open cylinder. Finite admissible sets, extended by zeros outside the set, belong to K. Each infinite S in K is threaded by single clouds as in BoundedDegreeAlgebraicThreading.md. Indeed choose one admissible assignment for each S∩P_m. The moduli tend to infinity since assignments are injective and |S∩P_m| tends to infinity. Consequently |S∩[0,N]| is bounded by O_S((log(N+2))^k) for the fixed exponent k=binom(h+D,D)−2. It follows for **every** S∈K, including finite sets, that

    |S∩[0,N_j]| / |A∩[0,N_j]| → 0.

The constant in the numerator may depend arbitrarily on S.

Suppose there are fractional covers of arbitrarily large prefixes with total weight at most C. After division by C and assignment of any leftover mass to the empty set, these covers are probability measures on K. For every point of a covered prefix its inclusion probability is at least 1/C. Pass to a weakly convergent subsequence of measures on the compact metrizable space K. More elementarily, diagonalize the probabilities of all finite cylinders and extend the consistent limits to a probability law μ. For each fixed a∈A the inclusion indicator is the indicator of a clopen cylinder, hence μ{S:a∈S}≥1/C.

The μ-average of the displayed relative count is therefore at least 1/C for every j. But the ratio lies in [0,1] and tends to zero for every S. Bounded convergence makes its μ-average tend to zero. This contradiction proves divergence of the fractional covering numbers.

For a finite prefix the family of distinct admissible subsets is finite even though the parameter space of possible fields and clouds is infinite. The finite linear-programming dual of fractional covering maximizes Σ_a w_a over w_a≥0 subject to Σ_{a∈F}w_a≤1 for every admissible F. Dividing an optimal dual vector by its total mass gives the asserted probability weights when the fractional cover number exceeds 1/ε. This proof gives no computational cutoff on field sizes for classifying admissible subsets and no rate for the divergence.

## Consequences for the infinite B3 question

The elementary infinite greedy B3 sequence has a_n=O(n⁶), so the conclusion already produces weighted finite integer B3 obstructions without assuming a negative answer to Erdős 41. A hypothetical critical B3 sequence a_n=O(n³) would satisfy the same result. The obstruction applies to covering such a sequence by the stated class of algebraic templates; whether a critical sequence exists without such a representation remains open.

The proof above also applies to any hereditary class whose infinite threaded members have relative upper density zero along the same selected windows. In the present case the algebraic recurrence theorem supplies that hypothesis.
