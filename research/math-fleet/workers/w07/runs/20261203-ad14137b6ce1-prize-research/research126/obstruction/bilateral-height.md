# A primitive-height inequality for two different summand sets

Let X={x₁<…<x_m}, Y={y₁<…<y_m} be sets of positive integers of the same size m≥2; they need not be disjoint. Suppose exactly k distinct primes divide at least one of the m² cross sums x_i+y_j. Let H=max_{i,j}(x_i+y_j)/gcd(x_i,y_j). Then

    Σ_{p<2m}(2m−p) log p < k [m log H + 2m log(2m)].

The sum is over primes and is asymptotic to 2m². Thus any such sequence with k=o(m/log m) requires log H/log m→∞. When X and Y are two disjoint subsets of a single clique, the statement applies without invoking any forbidden diagonal pair. It does not solve the unrestricted one-set question.

The underlying normalized Cauchy determinant is strictly less than one, giving

    ∏_{i,j}(x_i+y_j) > (∏_{i<j}(x_j−x_i)(y_j−y_i)) · sqrt(∏_i (2x_i)(2y_i)).

A direct check also suffices: for i<j, (x_i+y_j)(x_j+y_i) exceeds (x_j−x_i)(y_j−y_i), since the former exceeds x_j y_j and the latter is smaller than x_j y_j. The remaining diagonal cross terms satisfy x_i+y_i≥2sqrt(x_i y_i).

For a prime p let D_p be the valuation of the positive ratio of the two sides. This half-integral valuation means the ordinary difference of the log-prime exponents, including the half factors for individual double operands. The comparison gives Σ_p D_p log p>0 with finite support. At depth j≥1, let n_r,m_r denote the counts in X,Y in residue class r modulo p^j. Pairing X_r with Y_{−r} gives the depthwise contribution

    Σ_r [n_r m_{−r}−binom(n_r,2)−binom(m_{−r},2)
                     −(1/2)1_{r=−r}(n_r+m_{−r})].

For a self-opposite residue the summand is −(n_r−m_{−r})²/2≤0. Every nonself residue r≠0 has a well-defined p-valuation u<j. Its summand is at most (n_r+m_{−r})/2, and it is nonpositive if either population is zero. When both populations are positive, choose x,y of these residues. They have common p-valuation u, and p^{j−u} divides their primitive sum (x+y)/gcd(x,y). Thus no nonself positive term occurs at normalized depth l=j−u with p^l>H. At any fixed l, summing the upper bounds (n_r+m_{−r})/2 over all u and all residues of valuation u counts each operand at most once, since its own p-valuation fixes u and hence j. The contribution from every supporting prime is bounded by D_p log p≤m log H.

If p divides no cross sum, the residue sets X mod p and −Y mod p are disjoint. Writing s_X,s_Y for their cardinalities gives s_X+s_Y≤p. There are ≥(m−s_X)+(m−s_Y)≥2m−p equal-residue pairs within the two sets at depth 1. Every other term in D_p is nonpositive. Hence D_p≤−(2m−p) for missing p<2m, and D_p≤0 for every other missing prime. Insert these bounds into Σ D_p log p>0 and bound the loss at the at most k supporting primes below 2m by 2mk log(2m). The prime number theorem and partial summation give the stated coefficient.
