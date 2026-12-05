# The cyclic profile of a logarithmic integer witness

Suppose an infinite `S⊂N₀` has ordered ordinary counts `r_S(n)∼c log n`, `c>0`. For each cutoff `N`, view `T_N=S∩[0,N)` as a set of residues modulo `N`. The measures

    ν_N = (c N log N)⁻¹ Σ_{0≤s<N} r_{T_N}^{cyc}(s) δ_{s/N}

converge weakly on the unit circle to the density

    h(x) = (4/π) arctan(1/√x),     0<x<1.

In particular the maximum cyclic row is `(2c+o(1))log N`, whereas the row `N−1` is `(c+o(1))log N`. These facts impose a nonconstant ratio across a genuine witness's prefix when the prefix is treated as a modular template.

**Counting function.** Put `F(t)=Σ_{a∈S}e^(−ta)`. Absolute convergence and nonnegativity give `F(t)²=Σ_n r_S(n)e^(−tn)`. The logarithmic comparison sequence has `Σ_n log(n+1)e^(−tn) ∼ t⁻¹ log(1/t)`: after subtracting `log(1/t)` termwise, the absolute remainder is `O(t⁻¹)`. For `t(n+1)≤1` compare `−log(t(n+1))` with its decreasing integral; for `t(n+1)>1` use `log u≤u` and the geometric-series first moment. The error from replacing `r_S(n)` by `c log(n+1)` is little-oh of the main sum by splitting off a fixed finite initial segment. Consequently `F(t)∼√c t^(−1/2)√log(1/t)` as `t↓0`.

Apply the Laplace–Stieltjes form of Karamata's Tauberian theorem to the positive counting measure `Σ_{a∈S}δ_a`. If its transform is asymptotic to `t^(−ρ)ℓ(1/t)` for `ρ>0` and slowly varying `ℓ`, its cumulative mass at `X` is asymptotic to `X^ρ ℓ(X)/Γ(1+ρ)`. Here `ρ=1/2`, `ℓ(X)=√(c log X)` and `Γ(3/2)=√π/2`. Thus `|S∩[0,X]|∼2√(cX log X/π)`. [Bingham, Goldie and Teugels, *Regular Variation*, Theorem 1.7.1, also summarized in Meerschaert and Scheffler](https://pmc.ncbi.nlm.nih.gov/articles/PMC3955396/)

**Cyclic convolution.** Let `σ_N=(cN log N)^(−1/2) Σ_{a∈T_N}δ_{a/N}` on `[0,1]`. The counting asymptotic gives `σ_N([0,x])→2√(x/π)` for every fixed `0<x≤1`; subtracting the possible endpoint at `N` has vanishing normalized effect. At `x=0` the limiting mass is zero. Hence `σ_N` converges weakly to `dt/√(πt)` on `(0,1)`. The product measures converge weakly on the compact square. Addition modulo one is continuous to the circle, so the pushforwards converge and the discrete pushforward is exactly `ν_N`.

For `0<x<1` the density of the limiting circle pushforward is the sum of the two ordinary convolution densities for `x` and `1+x`. The first is `1` by the arcsine integral. The second is

    π⁻¹ ∫_x^1 dt / √(t(1+x−t)) = (4/π) arcsin(1/√(1+x)) − 1.

Their sum equals `h(x)`. Its total integral is `4/π`, the square of the limiting prefix measure's mass.

**Maximum row.** Every cyclic row is at most `r_S(s)+r_S(s+N)≤(2c+o(1)) log N` uniformly in `s<N`, bounding finitely many initial rows separately. For each fixed `0<a<b<1`, weak convergence gives the limiting average of `r_{T_N}^{cyc}(s)/(c log N)` on `[aN,bN]` as the average of `h` on `[a,b]`. Taking `a,b` tending to zero gives the matching lower bound for the limiting inferior of the maxima because `h(0+)=2`. Finally the row at `N−1` contains exactly the ordinary representations of `N−1`; the alternative sum `2N−1` exceeds the prefix-pair maximum.
