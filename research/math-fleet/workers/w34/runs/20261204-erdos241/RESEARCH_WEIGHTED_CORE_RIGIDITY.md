# Which label weights preserve the vanishing central cubic

Worker w34, Erdős 241. These are written necessary conditions at the scalar upper threshold. They narrow a proposed polarization argument. They do not prove the coefficient-one integer upper bound.

Use the stationary process, its completed mixed cubic and the principal sixth-moment exhaustion from the companion core notes. Set I=[0,1], c=c_* and λ=2/c. The optimizer μ on I is symmetric about 1/2 and nonatomic, g=d(μ*μ)/dx belongs to L² with ∫g²=c, and for s=x+y−z the law of s under μ³ is h(s)ds, with h=c a.e. on I and λh≤2 globally. Reflect w=1−z, so x,y,w are iid μ and s=x+y+w−1. All expectations below concerning a cubic field use the Wick-centered mixed cubic, subtracting its two contractions. This centering depends on the weights.

## The exact nullspace and a coercive one-label estimate

For every symmetric mixed tensor K (symmetry in its first two roles) in L²(μ³), the exact sixth-moment formula after principal exhaustion gives

    E|W(K)|² = ∫ [2 Var(K|s)+(2−λh(s))|E(K|s)|²] h(s) ds.                 (1)

Indeed Gaussian contraction gives 2||K||², and the principal loss is λ∫|h(s)E(K|s)|² ds. Conditional expectation is bounded in the needed norm because λh≤2. Finite-rank approximation extends this identity to the completed tensor. On the central band, the full nullspace consists of functions only of s, up to μ³-null sets. Polarization pairs any other tensor with these nulls to zero and supplies no additional tensor with zero norm.

Consider K=1_I(s) f(w). Write g_u(s)=g(s+1−u) and ω(u)=∫_I g_u, so that the conditional law of the singled-out label w given s is g_u(s)dμ(u)/h(s). Define Af(s)=∫g_u(s)f(u)dμ(u). Then

    E|W(K)|²=2[∫ ω|f|² dμ − c⁻¹∫_I |Af|² ds].                          (2)

In fact ω≥1/2. The centered sum X+Y−1 has the law of X−Y by symmetry. For 0≤v≤1/2 let a,b be the μ-masses of the two end intervals of length v. Then P(X−Y>1−v)≤ab≤(a²+b²)/2≤P(0<X−Y≤v), since each ordered positive difference inside an end interval has size at most v. There are no atoms. Every length-one window [−v,1−v] with v∈[0,1] therefore captures at least half of the difference law, using symmetry for v>1/2. This proves the assertion about ω.

By (2), T=A/√c from L²(ω dμ) into L²(I) is a contraction. Its constant direction attains norm equality because A1=h=c, and ∫ω=c. Its Hilbert–Schmidt norm satisfies

    ||T||²_HS = (1/c)∫_I∫g_u(s)²/ω(u) dμ(u)ds ≤ 2−(1−c)²/c.              (3)

The full-line integral of ∫g_u²dμ(u) is c. Outside I, the signed-sum density has mass 1−c on length two, and ∫g_u²dμ≥h². This gives an omitted integral of at least (1−c)²/2. Subtract the unit squared singular value of the constant direction from (3). On its orthogonal complement the operator norm squared is at most 1−(1−c)²/c. In particular

    E|W(1_I(s) f(w))|² ≥ [2(1−c)²/c] inf_a ∫ω |f−a|²dμ
                        ≥ [(1−c)²/c] Var_μ f.                              (4)

Reflection transfers this to a weight on z. For a symmetric weight on the two positive roles, conditional exchangeability gives Var[(f(x)+f(y))/2|s]≥Var[f(w)|s]/4, since Var[f(x)+f(y)+f(w)|s]≥0.

For K=1_I(s)(f(x)+f(y)+b(w)), put d=f−b. Its component orthogonal to role-symmetric functions is (d(x)+d(y)−2d(w))/3 times 1_I(s), and has conditional mean zero. Its squared tensor norm equals (1/3)E[1_I(s)|d(x)−d(y)|²] by exchangeability. For x and y in opposite halves, the μ-probability that s lies in I given x,y is at least 1/2. The expectation of |d(x)−d(y)|² times the opposite-half indicator is at least Var_μ d. This follows by expanding the two half means and conditional variances, since the half masses are 1/2 each. Thus (1) gives E|W(K)|²≥(1/3)Var_μ(f−b).

## A transfer of logarithmic derivatives

Define the overlap kernel J(u,v)=∫_I g_u(s)g_v(s)ds. It is continuous in u,v by translation continuity in L². The argument below compares finite differences before differentiating. It does not differentiate g, h or μ.

Suppose first that a continuously differentiable function f satisfies f(x)+f(y)+f(w)=φ(s) almost everywhere on the core. There is a single μ-full set of good base labels u for which the identity holds for μ²-almost every pair x,y at fixed w=u, restricted to the core. For any two good labels u,v, subtract the identities using that same pair x,y. With δ=v−u this gives

    φ(s+δ)−φ(s)=f(v)−f(u)

for Lebesgue-almost every s with g_u(s)>0 and s,s+δ in the core. This uses only that g_u is the conditional density of the output before the core restriction. The same finite-difference argument works multiplicatively if a(x)a(y)a(w)=ψ(s), a is differentiable and nonzero μ-a.e. One then obtains ψ(s+δ)/ψ(s)=a(v)/a(u) for good u,v with nonzero values. In this case ψ is nonzero h(s)ds-a.e. on I.

Fix u₀,v₀ in supp μ where J(u₀,v₀)>0, and where the logarithmic derivative, if used, is defined. There is a closed subinterval of the interior core on which the overlap integral is positive. By continuity on that subinterval this remains true for all base points in sufficiently small neighborhoods U,V of u₀,v₀. Choose such neighborhoods of arbitrarily small diameter; both restricted measures μ_U,μ_V have positive mass. The differences of each restricted iid pair have L² densities ℓ_U,ℓ_V by domination by the full difference density, a translate of g. The cross-difference density exists and is in L² by the same domination. Plancherel gives

    ∫ℓ_U(δ)ℓ_V(δ)dδ = ||μ_U*μ̃_V||²₂ > 0.

Hence the two families have a common nonzero difference δ with positive conditional mass on good ordered pairs (u,u+δ) in U and (v,v+δ) in V. More explicitly, restricting the iid pair measures to the products of the full-measure good sets changes neither difference density, and disintegrating each restricted pair law over its difference gives the assertion for almost every δ where both densities are positive. The diameter bound makes |δ| tend to zero and keeps s+δ in the core for s in the fixed interior interval. The overlap of g_u and g_v there has positive Lebesgue measure. The two finite-difference identities at that same output s imply equal increments f(u+δ)−f(u)=f(v+δ)−f(v), or equal ratios a(u+δ)/a(u)=a(v+δ)/a(v). Taking shrinking neighborhoods yields f′(u₀)=f′(v₀), or a′(u₀)/a(u₀)=a′(v₀)/a(v₀). This difference-quotient argument also applies to complex-valued functions by integrating their derivative along real intervals.

Whenever a bounded measurable function D on the label space agrees on μ²-almost every pair with J(u,v)>0, its conditional variance given s vanishes on the core. Indeed c² Var(D|s) is one half the integral of |D(u)−D(v)|²g_u(s)g_v(s) against μ² there. Equations (1) and (4) then force D to be μ-a.e. constant. Apply this to f′, or to the bounded injective transform t↦t/(1+|t|) of the logarithmic derivative on its full-measure domain. Continuity gives f′ constant on supp μ in the additive case. No full-support assumption was used.

## Classification for analytic filters

Suppose f,b are complex real-analytic on a common connected open neighborhood of I and K=1_I(s)(f(x)+f(y)+b(w)) has zero cubic variance. The contrast bound in the first section forces f−b constant on supp μ, hence throughout I by analyticity and nonatomicity. The derivative result forces f′ constant on I by the same principle. Thus K is affine in s there. For functions merely C¹ the conclusion established here is that f−b is μ-a.e. constant and f′ is constant on supp μ when the three role functions are the same on that support. This argument makes no claim about arbitrary behavior on its complementary gaps.

Next let a,b be nonidentically-zero analytic functions on such a neighborhood and assume K=1_I(s)a(x)a(y)b(w) has zero cubic variance. By (1) K solely depends on s on the core. Its value is nonzero there almost surely, since the isolated zeros of each filter have zero μ-mass. Exchange x and w to obtain a(x)b(w)=a(w)b(x) for almost every opposite-half pair x,w: the third label puts their triple into the core with probability at least 1/2. Fubini on the two half products now forces b=C a on supp μ for one nonzero constant C, and hence everywhere on I. Use the preceding ratio argument to get a′/a constant μ-a.e. on the complement of the isolated zeros. The analytic function a′−τa therefore vanishes identically for one complex τ. Thus a(x)=c₁ exp(τx), b(x)=c₂ exp(τx) with both constants nonzero. Conversely these weights make the restricted tensor depend only on s.

For one weighted field the negative role in reflected coordinates is b(w)=conj(a(1−w)). Its exponential rate is −conj(τ), so equality requires τ=−conj(τ). Hence the entire list of nonzero analytic filters preserving the vanishing localized mixed cubic comprises constant-amplitude linear phases. Such a phase gives a time translation of the original field. This uniqueness is for the completed central-band Wick-cubic null equation; it does not establish absence of accidental common zeros of different fields or rule out dependencies of higher degree.
