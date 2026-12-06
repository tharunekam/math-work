# Natural scaling adjoint for even Schatten moments

Let S₀ be the symmetric naturally scaled distance matrix, J the constant projection, X=J−S₀, T=S₀+E the naturally scaled relabelling and S=VTV its exactly stochastic scaling. Write V=I+Y, Y=diag(y), b=E1, δ_d=f(d)−d, q=Σδ_d²/n², and s≥‖y‖². All these matrices commute with path reflection. Assume X≥0 and its operator norm on the even subspace is ≤u<1. Let p be odd, K=X^p, c_i=(X^{p+1})_ii and h=(I+S₀)⁻¹c on that subspace. The inverse there has norm at most 1/(1−u). Put K’_ij=K_ij+h_i+h_j. Use natural scales a_i=n u_i, so E_ij=δ_|i−j| a_i a_j/n².

The exact row equation is (I+S₀)y=−b−Ey−Yb−YTy. Expand tr K(S₀−S), using S₀K=−X^{p+1}. Its linear term in y is 2⟨c,y⟩. Substitute the row equation through h. The resulting expression is

    −Σ_ij K’_ij E_ij −2Σ_i y_i Σ_j K’_ij E_ij
    −tr(K Y S₀ Y) −tr(K Y E Y) −2⟨Yh,Ty⟩.

Since S₀=J−X and K,X≥0, tr(K Y S₀ Y)≤yᵀKy/n≤u^p s/n. For the next term, tr(K Y E Y)≤‖E‖op tr(YKY)≤‖E‖op s max_i K_ii. Finally, |⟨Yh,Ty⟩|≤‖h‖∞‖T‖op s. Nonnegative symmetric T has operator norm bounded by its maximum row sum r.

For each d≥1 set A_d=−2Σ_{i+d<n} a_i a_{i+d} K’_{i,i+d} and w_{d,i}=Σ_{|i−j|=d} a_i a_j K’_ij. Let α=min_{d<n−1}(A_d−A_{d+1}) and g=max_{d<n−1}‖w_d−w_{d+1}‖₂. The prefix sums P_d=Σ_{j≤d}δ_j are nonnegative, with ΣP_d=n²q/2. Summation by parts bounds the two linear expressions above from below by qα/2−q√s g. Altogether, writing B=J−S,

    tr K(B−X) ≥ qα/2 − q√s g − s[u^p/n + ‖E‖op max_i K_ii + 2r‖h‖∞].

Convexity of tr B^{p+1} on real symmetric matrices gives tr B^{p+1}≥tr X^{p+1}+(p+1)tr K(B−X). For p=1 the exact identity includes the additional nonnegative term ‖B−X‖_F².

The checker encloses the natural matrices and their powers by integer intervals. A floating-point iteration suggests an even vector ĥ. The exact integer residual gives ‖h−ĥ‖∞≤‖(I+S₀)ĥ−c‖₂/(1−u), so neither the convergence nor the rounding of that iteration enters the claimed inequalities. It then encloses the adjusted lags, their vector increments, and both diagonal constants. This is an independent support plane; the original unadjusted bound can be retained wherever stronger.
