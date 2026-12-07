# Signed reflection-sector Frobenius bounds at order 48

Let h_i be the true dimensionless natural Sinkhorn scales and let R reverse the site coordinates. For any real signed displacement vector δ=(δ₁,…,δ₄₇) whose entries sum to zero, set δ₀=0 and Eᵢⱼ=hᵢhⱼδ_|i−j|/48². Suppose L=Σδ_d²>0 and put v=48²‖E‖²_F/L. The result applies in particular to δ_d=f(d)−d for any band permutation f.

For each line (σ,a,b,g) use slope a and offset b in units of 1/1000 and g in units of 1/10000000. The following comparison holds.

    σ · 48² tr(RE²)/L ≤ (a + 1/100000) v + b + g(Σdδ_d)²/L.

For band permutations Σdδ_d=−L/2. The three new marked lines therefore give signed upper bounds .044+.000005L, .036+.000025L and .25v+.000005L, each plus .00001v. There are eight positive-sign lines and four negative-sign lines. For example, for σ=1 one may take the minimum of .186, .25v+.106, .5v+.049, .75v+.011, and .901v, followed by adding .00001v. Since E is symmetric and commutes with R, its restrictions to the ±1 eigenspaces of R have squared Frobenius norms (‖E‖²_F ± tr(RE²))/2. This allows a separate bound for either sector. Subsequent reflection-invariant orthogonal projections do not increase the Frobenius norm in either sector. Multiplying on both sides by a positive diagonal reflection-invariant matrix with largest entry M multiplies the Frobenius norm by at most M² and its square by at most M⁴.

## Integer verification

Use S=10⁹ and the positive symmetric trial vector c with c_i/S approximating h_i. The standard raw row-sum and overlap certificate in scale.js bounds each ratio h_i/(c_i/S) between 1/F and F with F=1.000001. For each distance d let W_d be the sum of c_i²c_j² over all ordered pairs with |i−j|=d. Define C_de by the same sum restricted to |47−i−j|=e. Reflection of i proves C is symmetric. For the trial kernel the scaled Frobenius square and signed trace have respective numerators δᵀdiag(W)δ and δᵀCδ, with common denominator 48⁴ S⁴.

For integer parameters A=1000a and B=1000b, the exact matrix A diag(W)+B·48² S⁴ I−1000σC+1000g·48² S⁴ ddᵀ is positive definite on the zero-sum hyperplane in ℝ⁴⁷. The regular basis e_i−e₄₇ gives a 46×46 integer matrix. The verifier computes all leading principal minors by exact Bareiss elimination and checks that every pivot is positive. Sylvester’s criterion proves the claimed nominal comparison. No eigenvalue approximation enters this step.

Replacing nominal weights by true weights changes each weight by at most the relative factor F⁴−1. For the signed trace, the weighted sum of |δ_dδ_e| is at most δᵀdiag(W)δ by 2|xy|≤x²+y² and reflection of i, including the discarded distance zero. Also the nominal squared norm is at most F⁴ times the true squared norm. Consequently the added slope is bounded by (F⁴−1)(a+F⁴), which the verifier checks is at most 10⁻⁵ for every line. The offset b is unchanged.

Run `node run.js` to regenerate all 552 positive leading minors from the original dimension and reproduce the stored receipt. This controls the Frobenius norm of a signed perturbation and does not invoke an absolute-value Fourier majorant.
