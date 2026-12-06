# Every distance permutation at orders 120 through 124

Let Dᵢⱼ=|i−j|, let Aᵢⱼ=f(|i−j|) for any permutation of the positive distances with f(0)=0, and put q=Σ(f(d)−d)²/n². For each order in this interval,

    log(per A / per D) ≥ q/256.

The previous comparison applies at every order from 125 upward. Any nonidentity f has q≥2/124²>.000010.

Run `node cutoff-120.js natural-profile/profile.json`. The natural permanent input is the exact order-by-order computation in ../../arithmetic/natural-normalized-21-169.json at revision 8c64fe3181350f852f62279588f2574b417d4a65. The wrapper checks 1.191≤F₀≤1.1921 for every order. The signed tagged cubic omitted-minor table at 6adac45d5c4659aaeff066595c4f451abd404c0e supplies K₁≤3.905, K₂≤13.163 and half-range≤6.414. All scale enclosures, signed lags, Gram estimates, Fourier norms and assignment moment tables are checked on the stated orders. The floating-point iteration only proposes natural scales subsequently enclosed by exact comparisons.

For the small Taylor remainder write Y=diag(v−1), t=max|vᵢ−1|, and B₀ for the positive semidefinite, centered natural kernel. At any α>0 the scale increment YB₀+B₀Y+YB₀Y is dominated as a symmetric bilinear form in absolute value by the positive covariance αB₀+(1+1/α)YB₀Y. This follows by applying 2|〈B₀¹ᐟ²x,B₀¹ᐟ²Yx〉|≤α〈B₀x,x〉+α⁻¹〈B₀Yx,Yx〉. Apply the centering projections as in cutoff-125.md and add the Fourier majorant and positive rank-one error. Recalculate this covariance's Frobenius bound, its maximum diagonal, and its contraction against B₀ for each α. The tested fractions α/t are .10,.20,.35,.55,.75 and 1. Comparisons for a given diagram order may take the minimum of the resulting whole bounds. The α=t complex-circle estimate continues to control the high tail. For cubic and quartic Taylor terms the signed increment itself satisfies

    ‖G‖F ≤ (2+t) sqrt(.391 ‖v−1‖₂²/n) + v_max² sqrt(2 A₄ q/n) + γ.

Indeed the two scaling factors surrounding B₀ cost at most (2+t)‖YB₀‖F. Its squared norm is Σ(vᵢ−1)²(B₀²)ᵢᵢ and n(B₀²)ᵢᵢ≤.391. The last terms bound the scaled distance perturbation and the projected rank-one term. Substitution into the exact cubic and quartic remainders reduces the bound without imposing any sign condition on the perturbation.

The 205 small-displacement cells cover [.000010,.0075] with worst logarithmic slack .0150079. The 165 cells comparing the paired coefficients to their natural values cover [.0075,.024] with adjusted ratio at least 1.0001097. The 262 absolute medium cells cover [.024,.139] with adjusted stochastic lower at least 1.1955538. The capacity ladder starts at .480 and reaches .139. It supplies the exponent 1.238 wherever the small and medium methods request it. This proves strict increase for every nonidentity f throughout these five orders. The separate finite result reaches order 21, leaving the contiguous interval 22 through 119.
