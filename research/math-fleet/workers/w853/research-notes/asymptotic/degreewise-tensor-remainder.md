# A degreewise tensor bound for the nonlinear permanent remainder

Suppose a centered stochastic matrix is written S=J/n−B₀−G with B₀≥0, where J is the all-ones matrix and G is real symmetric with zero row sums. Let C be any positive semidefinite centered matrix satisfying −C≤G≤C in quadratic-form order. This includes the independently dominated Fourier perturbation, the scaled natural kernel increment and the rank-one term from the interpolation estimates.

Expand the normalized permanent as a sum of homogeneous degree-k terms, with sign (−1)^k. Up to a positive scalar depending only on n,k, its unsigned kth functional on X is

    T_k(X)=⟨w_k,X^{⊗k} w_k⟩,

where w_k is the indicator sum of all ordered k-tuples of mutually distinct site basis vectors. Indeed the tensor form sums products over an injective row tuple and an injective column tuple. Every matching occurs k! times. The remaining n−k rows of the J/n background give the same positive factor regardless of the matching. The representation applies to every real symmetric X.

Write T_k(B₀+zG)=Σ a_j z^j and T_k(B₀+zC)=Σ b_j z^j. For each placement of j increment factors, its form on B₀ and G has absolute value bounded by the form on B₀ and C. To see this, first restrict to the range of C. The inequalities imply ker C⊂ker G, so G=C^{1/2}KC^{1/2} for a self-adjoint contraction K. After applying B₀^{1/2} on unchanged slots and C^{1/2} on changed slots, the remaining tensor operator has norm at most one. Summing placements gives |a_j|≤b_j, and every b_j≥0.

For any r≥1 this gives the finite absolute estimate

    Σ_{j≥2}|a_j| ≤ T_k(B₀+rC)/r².

The same positive normalization multiplies both sides. A centered elementary symmetric polynomial bound |e_k(z)|²≤c(n,k) binom(n,k)(‖z‖₂²/n)^k bounds the normalized right side by c(n,k) h_k(B₀+rC)/r², with h_k the complete homogeneous symmetric polynomial of the eigenvalues. The standard complex-Gaussian identity is E‖Z‖₂^{2k}=k! h_k(Cov Z). The factor r⁻² also holds at r=1. Radius, a valid majorant C, and the degreewise bound c may be chosen separately at every k.

When the doubled-cycle polynomial of degree k is handled on its own, its Taylor remainder is nonnegative because its even-degree summand is a positive constant times E‖Bg‖₂^{k} for a real standard Gaussian g. At each k take the smaller of the absolute bound on the nonpaired remainder and the absolute bound on the complete coefficient above. Both give valid lower bounds for the whole signed remainder.

The estimate refines the previous scalar Cauchy-tail factor 1/[r(r−1)]. The finite-order implementation may use the positive recurrence k h_k=Σ_{j=1}^k tr((B₀+rC)^j)h_{k−j} and the finite last degree n. It does not by itself settle every distance permutation at a new order.
