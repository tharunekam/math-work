# The prefix square-sum and an overlap fallback on the scale path

Let delta_d=f(d)−d, L=sum delta_d² and P_d=sum_{k≤d}delta_k as in raw-abel-scale.md. Extend P by zero to all integer indices. Its nonnegative piecewise linear interpolant p on the real line has

    integral p = L/2,
    integral (p')² = L,
    integral p² = sum P_d² − L/6.

The last identity follows by integrating the square on each unit segment. The sharp one-dimensional Nash inequality is ||p||₂⁶ ≤ (27/(16π²)) ||p||₁⁴ ||p'||₂². To read the constant from Carlen and Loss, the normalized optimizer is proportional, up to scaling and translation, to 1+cos(x) on [−π,π], zero elsewhere. Its three integrals are 2π, 3π and π. See E. Carlen and M. Loss, *Sharp constant in Nash's inequality*, IMRN 1993, 213–215, doi:10.1155/S1073792893000224. With π>3.14 this gives

    sum P_d² ≤ .221 L^(5/3)+L/6.

The raw-abel forcing bound may therefore take its endpoint square root as sqrt(.221 q(q/n)^(2/3)+q/(6n²)), with the same multiplier 2m e. The separate raw row endpoints continue to use the established pointwise prefix bound. The finite Fourier estimates for the real signed distance matrix still have their earlier proof.

For the continued raw row targets on a step with proposal l≤v_i≤h, write r_+ for the raw row upper bound. The raw normalized kernel has common overlap at least the previously proved l₀²(1−4/n²)/(8r_+), where l₀≥1.0836 denotes the natural scale floor. Scaling each column by v and renormalizing the rows leaves at least l/h of this overlap. Every nonconstant real eigenvector of a stochastic matrix contracts in oscillation by its Dobrushin coefficient, so every nonconstant eigenvalue has absolute value at most 1 minus this new overlap. Consequently the lower bound on the smallest eigenvalue of I+P_u may take the maximum of this overlap and 1−kappa from the even-sector resolvent. Its constant eigenvalue is two. The same first-exit check as in continued-even-resolvent.md verifies each step before the improved enclosure is used.
