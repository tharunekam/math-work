# A positive matrix bound for the operator norm of a scaled distance perturbation

Fix an order n, natural scales a_i=n u_i(0), and F_d=diag(a)1_{|i−j|=d}diag(a). For a real perturbation of the positive distance labels write L=Σ_{d>0}δ_d². Then

    ‖Σ_{d>0}δ_d F_d‖op² ≤ L ρ(K),          K=Σ_{d>0} F_d⊗F_d.

Indeed, for a real unit vector x, apply Cauchy–Schwarz to the scalars xᵀF_d x, and express the sum of squares as (x⊗x)ᵀK(x⊗x). This is valid for every x. The matrix K is symmetric with nonnegative entries, so its spectral radius bounds all Rayleigh quotients.

For the positive Fourier majorant, if t_d are the real even Fourier coefficients of the absolute symbol, Parseval gives t₀²+2Σ_{d>0}t_d²=2L. Cauchy–Schwarz with these weights gives the corresponding upper bound Lρ(K+2F₀⊗F₀). Truncation to the n diagonals can only decrease the squared coefficient sum.

Write y_ij=a_i a_j w_ij for a positive test array w. The (i,j) entry of (K+2F₀⊗F₀)w equals a_i a_j times the sum of y on the two diagonals k−l=i−j and k+l=i+j. For K alone subtract 2a_i²a_j²w_ij. Therefore a complete matrix-vector multiplication uses O(n²) arithmetic operations, even though the matrix has n² rows and columns. Schur's weighted row bound is the maximum over i,j of the resulting entry divided by w_ij.

Run `node tensor-band-schur.js 60 124`. The positive integer proposals w are obtained by 22 iterations, with separate normalization on the parity components. The final row comparisons alone prove the bounds. Use the independently certified multiplicative 1.000001 enclosure for the natural scale proposals at each tested order. Every entry is monotone in the positive scales and has degree four, so the formula multiplies the proposal bound by 1.000001⁴. The signed operator directly uses the positive terms after omitting the double-counted central term.

In these 65 orders ρ(K)/n≤25.549359 and ρ(K+2F₀⊗F₀)/n≤25.586499. With scales b_i=a_i v_i and normalized perturbation diag(b)Ediag(b)/n², the first op bound is v_max² sqrt(25.549359 q/n). The Fourier majorant has op bound v_max² sqrt(25.586499 q/n). Frobenius and nuclear estimates retain their previously established constants. The result is independent of the precise arrangement of the permuted distance bands.
