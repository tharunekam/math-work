# All genuine Fourier coefficients survive independent interval rounding; zero is the unique maximum in the same hard example

The polynomial dictionary obstruction in genuine-balanced-input-defeats-polynomial-physical-dictionaries.md uses an authentic heavy selector. On the very same positive-density original marks, the largest Fourier coefficient can be forced to be uniquely the zero frequency. These two statements hold simultaneously on one binary coloring. This distinguishes the actual limitation proved for arbitrary-heavy selection from a possible strategy that always chooses a largest genuine coefficient.

## Uniform finite Fourier rounding

Fix N₀≥1 once and for all. Let W⊂F_p be an interval with |W| comparable to p. Let f₀:F_p→[−1,1] vanish outside W and have zero sum. Independently include each x∈W in B with probability (1+f₀(x))/2. Put α=|B|/|W| and F_B=1_W(1_B−α).

For j≤N₀, h∈F_p^j, let C_h(k;F) denote the normalized physical Fourier coefficient of the true j-fold real multiplicative derivative at k. If the 2^j subset sums of h are distinct, then, uniformly at EVERY such h and EVERY k,
\[
 |C_h(k;F_B)-2^{-2^j}C_h(k;f_0)|=O_{N_0,W/p}\big(\sqrt{\log p/p}\big)
\]
with probability 1−o(1). The estimate holds at all j≤N₀ at once.

First center at 1/2, writing F*=1_W(1_B−1/2). For nondegenerate h, independence gives the displayed target exactly as E C_h(k;F*). For fixed j,h,k, changing one original bit at y affects at most 2^j basepoints x in the normalized sum defining C_h(k;F*), since x+ω·h=y for some cube vertex ω. Each affected product changes by at most one: the factors in F* have absolute value at most 1/2 and the phase has absolute value one. Each real or imaginary component therefore has bounded-differences constant 2^j/p per site. The sum of squared constants is at most 4^j/p. Conditional Hoeffding's lemma along the sequential exposure martingale, followed by the exponential Markov bound, gives
\[
 \Pr\{|C_h(k;F^*)-\mathbb E C_h(k;F^*)|>t\}\le4\exp(-p t^2/4^j).
\]
There are at most (N₀+1)p^(N₀+1) choices. Taking t=2^N₀ sqrt((N₀+4)log(p)/p) makes their union error o(1). Separately α has mean 1/2 and differs from it by O(sqrt(log(p)/|W|)) with probability 1−o(1). A telescoping product bounds |C_h(k;F_B)−C_h(k;F*)| by 2^j|α−1/2| simultaneously for all h,k. This proves the claim.

There is an exact version at degenerate cubes as well. Collate identical shifts v=ω·h, with multiplicities m_v. The expectation at x for F* is zero unless x+v∈W for every distinct v. If all lie in W it is exactly 2^(−2^j) times the product of f₀(x+v) over the v with odd m_v, since independent signs squared equal one. Thus the same concentration argument uniformly approximates the appropriately collapsed target even for every degenerate h.

## A uniform gap for a nonnegative source derivative

Let u:F_p→[0,1] have mean m>0. For p≥8/m every nonzero k satisfies
\[
  |\widehat u(k)|\le m-m^3/16 .
\]
Choose a maximizing phase for the real part of the Fourier coefficient (if the coefficient is zero the result follows directly). The p characters e_p(kx) run once through all p-th roots. An arc of angular radius m/8 in turns contains at most pm/4+2≤pm/2 of these physical sites. As individual weights are at most one, at least m/2 of the normalized weight lies outside this arc. At those sites 1−cos(2πt)≥8||t||²≥m²/8, since sin(πu)≥2u on [0,1/2]. The real deficit integrated against u is at least m³/16. The estimate applies in every direction simultaneously and is uniform over k.

## Application to the registered hard family

Use N₀=n for any fixed registered k from the original construction. Before rounding, every retained h has a nonnegative true derivative u_h=Δ_h f₀ bounded by one and of mean m_h≥η_n, because the selected nonzero coefficient has magnitude at least η_n. Discard the O_n(p^(n−1)) degenerate h. On the remaining positive-density family all the following bounds are simultaneous after choosing one B on the uniform high-probability event:

* The specified nonlinear physical frequency k₀ remains genuinely heavy with magnitude at least 2^(−2^n)η_n/2.
* The zero frequency exceeds EVERY nonzero Fourier magnitude on that same row by at least 2^(−2^n)η_n³/32, for sufficiently large p. Indeed the common approximation error is eventually less than 2^(−2^n)η_n³/64, and both magnitudes are stable under a complex coefficient perturbation.
* The true original interval increment of at least 1/128 is an additional event of probability 1−o(1), so it can be retained with these full-spectral assertions.

The badly synchronized six-Freiman heavy selector and the identically zero, uniquely maximizing selector coexist at each such physical direction. Choosing the maximum is a genuine positive solution of the frequency-model subproblem on this family. No assertion about maximizing selectors of other balanced inputs follows from this construction.
