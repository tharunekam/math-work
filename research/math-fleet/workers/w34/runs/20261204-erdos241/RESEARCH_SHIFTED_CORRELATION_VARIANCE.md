# A variance bound for the shifted six-label correlations

Erdős 241, worker w34, December 5, 2026 UTC. Let Λ be the limsup of f(N,3)^3/N. Along sequences approaching Λ, uniformly over integer shifts, the earlier trimmed-marginal argument bounds each limiting shifted six-label coefficient by 2 E[2/(2+|X−Y|)]. The balanced three-plus/three-minus count requires a nonzero shift; the four-plus/two-minus count allows every shift. Here X,Y are independent from an arbitrary limiting spatial law μ of the rescaled labels.

Both limiting coefficients are strictly less than 24/13. In fact the computation below gives a common upper bound below 1.84613. This improves the earlier 28/15 estimate over the entire possible range of Λ. The coefficient-one asymptotic for the cardinality remains open.

## The pair-distance density

Write μ̃ for the image of μ under reflection, and ν=μ*μ*μ̃. The signed triple multiplicity bound gives ν≤(2/Λ) dx. The pair-difference law ρ=μ*μ̃ has an even L² density k with ∫k²≤2/Λ. One way to see this is to choose a positive even smooth probability approximate identity φ_h. Fubini gives

    ∫ |ρ*φ_h|² = ∫ [ν*φ_h*φ_h](x) dμ(x) ≤ 2/Λ.

Take a weak L² subsequence and identify its distributional limit with ρ. Since the support of ρ lies in [−1,1], the distance R=|X−Y| has a probability density w(t)=2k(t) on [0,1]. The already verified global lower bound gives Λ≥1. Consequently ∫₀¹(w−1)²=2∫k²−1≤3. The hereditary interval mass constraint gives ER≥1/5 by the symmetric quantile calculation. No smoothness or bounded density of μ itself is needed.

## Centering a test function

Put L(t)=2/(2+t), a=∫₀¹ L(t)dt=2 log(3/2), and choose b=151/500. On the unit interval with Lebesgue probability, ∫L²=2/3, ∫tL=2−2a, and Var(t)=1/12. For g(t)=L(t)+bt,

    Var(g) = 2/3−a²+2b(2−5a/2)+b²/12.

Apply Cauchy–Schwarz to ∫(g−∫g)(w−1) and subtract b ER. This gives

    E L(R) ≤ a+3b/10+sqrt(3 Var(g)) < 12/13.

For a rational arithmetic check use a=4∑_{j≥0} 1/[(2j+1)5^(2j+1)], obtained by integrating the geometric series for 1/(1−x²) from 0 to 1/5. The first six terms sum to A=27440167952/33837890625. The tail is at most e=1/3808593750. The polynomial V(A)=2/3−A²+2b(2−5A/2)+b²/12 decreases on [A,A+e]. With Z=12/13−A−e−3b/10, direct rational arithmetic gives Z=75825891443/3519140625000>0 and Z²−3V(A)>1/2000000. Thus the strict comparison does not depend on a floating-point approximation. The same rational enclosure gives 2(A+e+3b/10+sqrt(3V(A)))<1.84613.

This calculation also applies to any other spatial law on [0,1] satisfying the same two input inequalities on w and ER.
