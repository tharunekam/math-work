# A restriction on inhomogeneous periodic rounding for Erdős 66

Assume `r_A(n)=c log n+o(log n)` for the ordered sum-count of a fixed set `A⊂ℕ₀`, with `c>0` and natural logarithms. This argument gives a necessary condition; it does not assert mathematical priority.

For any fixed `0≤u<v<∞`, let `q_N` be any positive integers tending to infinity with `q_N/N→0`, let `b_N` be any unit modulo `q_N`, and allow any real translations `β_N`. For arbitrary arcs `J_N` of the unit circle, even when their endpoints vary with `N`, one necessarily has

`#{a∈A∩[uN,vN] : {b_N a/q_N+β_N}∈J_N} = (|J_N|+o(1)) · |A∩[uN,vN]|`.

Here the absolute error in the proportion tends to zero; this does not give a relative count for a single shrinking residue. In particular no scheme restricting that fraction to a fixed proper arc at an infinite sequence of scales can solve Erdős 66, even if the period, unit multiplier, phase and arc change at each scale.

## Uniform estimate for damped Fourier sums

Put `e(y)=exp(2πiy)`, `||θ||=dist(θ,ℤ)`, `L_N=sqrt(N log N)`, and fix `s>0`. Write `F_N(s,θ)=∑_(a∈A) exp(−sa/N)e(aθ)`. Absolute convergence and ordered convolution give exactly

`F_N(s,θ)²=∑_(n≥0) r_A(n) exp(−sn/N)e(nθ)`.

Define `w_n=(log n)exp(−sn/N)` for `n≥1` and `w_0=0`. For fixed `s`, `∑w_n~(N/s)log N` by, for example, a Riemann sum after `log n=log N+log(n/N)`; the second term has total absolute value `O_s(N)` by comparison with the integrable function `|log x|e^(−sx)`. Also `∑|r_A(n)−c log n|exp(−sn/N)=o(N log N)` after treating `n=0` separately and splitting at a fixed cutoff. This bound does not involve `θ`.

The sequence `(w_n)` is nonnegative and unimodal, with maximum `O_s(log N)`: its derivative on `(1,∞)` changes sign once where `x log x=N/s`. Summing by parts against the bounded geometric sums `|∑_(j=m)^n e(jθ)|≤1/|sin(πθ)|` yields `|∑w_n e(nθ)|=O_s(log N/||θ||)` for `||θ||>0`. Consequently

`|F_N(s,θ)|²/(N log N) ≤ o_s(1)+O_s(1/(N||θ||))`, uniformly in the angle.

At `θ=0`, positivity gives `F_N(s,0)/L_N→sqrt(c/s)`. In particular any angles with `N||θ_N||→∞` have normalized damped Fourier coefficient tending to zero. The width of the excluded arc is on the order `1/N`; no rate on the little-oh error is assumed.

## Sharp interval cutoffs

The measures `μ_N=L_N⁻¹∑_(a∈A)δ_(a/N)` converge against compactly supported continuous functions to the measure with density `sqrt(c/π)/sqrt(x)` on `(0,∞)`. One elementary justification uses its Laplace transform `sqrt(c/s)`: the identity `∫_0^∞x^(−1/2)e^(−sx)dx=sqrt(π/s)` yields convergence for positive integer `s`. For a compactly supported continuous `φ` on `[0,∞)`, approximate `φ(x)` by `e^(−x)P(e^(−x))` with pointwise error at most `εe^(−x)`. This follows by Weierstrass on `[0,1]` applied to the function `y↦φ(−log y)/y` for `y>0`, extended by zero near `y=0`. The integral error is bounded by `ε F_N(1,0)/L_N`, which is uniformly bounded for large `N`. The same argument with the limiting measure proves the asserted convergence. Since the limiting measure has no atoms, sharp interval cutoffs follow by upper and lower continuous approximants. In particular,

`|A∩[uN,vN]|/L_N→2sqrt(c/π)(sqrt v−sqrt u)`.

Now take angles with `N||θ_N||→∞`. The normalized twisted integral of any `e^(−x)P(e^(−x))` tends to zero by the damped Fourier estimate, and its approximation error is controlled by the same positive measure. For the indicator of `[u,v]`, use the preceding atomless convergence to bound the normalized positive mass of shrinking endpoint neighborhoods. This gives

`L_N⁻¹ ∑_(a∈A∩[uN,vN]) e(aθ_N)→0`.

## Moving periods and arcs

For every fixed integer `h≠0` and all sufficiently large `N`, the denominator `q_N` does not divide `h b_N`. Therefore `||h b_N/q_N||≥1/q_N`, and `N||h b_N/q_N||→∞`. The sharp cutoff result and the positive window mass give vanishing normalized Fourier coefficients at all nonzero fixed harmonics, unaffected by `e(hβ_N)`. Trigonometric-polynomial approximation gives uniform-measure convergence for each fixed arc. Finally bracket every moving arc by adjacent arcs from a fixed circle grid of mesh `1/K`, first sending `N→∞` for that finite grid, then `K→∞`. This proves the asserted moving-arc estimate.
