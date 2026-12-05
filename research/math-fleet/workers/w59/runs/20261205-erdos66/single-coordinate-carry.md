# A directly counted carry in the finite-field model

Let K=F_t for a prime t≥5, F/K of odd degree, and q=|F| with q/t⁹ sufficiently large. Use the antipodal slope construction and sparse origin correction of finite-field-flat.md. One may choose the *same* set A⊂F² to have the previously proved r_A(g)=m²+O(t^(3/2)) uniformly, m=(t−1)/2, and the following additional property. For every K-linear functional ℓ:F→K, every g=(u,z) with ℓ(u)≠0, and every interval I of consecutive residues in K, the number of ordered representations of g whose first summand (x,y) has ℓ(x)∈I equals

    (|I|/t)r_A(g) + O(t^(3/2)(log(2t))^(3/2)).

The constant is absolute and independent of the extension degree. In particular, writing U for the representative of ℓ(u) in [1,t−1], the two least nonnegative coordinate digits add without a carry exactly when ℓ(x)∈[0,U]. Their no-carry count has main term (U+1)r_A(g)/t.

## The signed parameter sums

Choose one representative per antipodal pair of K× to form R. A labeled summand pair has slopes r,s∈R. There are **no** pairs with h=r+s=0. Put τ=r/h and w=hz−u². The quadratic for x is equivalent to (x−τu)²=τ(1−τ)w. If w=0 there is exactly one x per eligible τ. At most one h is tangent, since u≠0 and hz=u² has at most one solution in h. Its entire contribution has absolute value ≤t.

Fix a nonsquare ν in K. For w≠0 choose d∈{1,ν} and v∈F× with v²=w/d. This is possible because F/K has odd degree. The solutions are precisely x=τu+v y with y∈K, y²=dτ(1−τ). Indeed an element of K is a square in F exactly when it is a square in K, and all roots of that quadratic over F then belong to K. For e_t(a)=exp(2πia/t) and a nonzero Fourier frequency k∈K, the weighted count at fixed h is a sum of e_t(aτ+b y), with a=kℓ(u)≠0 and b=kℓ(v), over this conic at τ≠0,1. Each term is multiplied by 1_R(hτ)1_R(h(1−τ)).

For (a,b)≠(0,0), the complete conic sum has absolute value ≤2√t. Insert the additive orthogonality relation for τ²−τ+y²/d=0. Its zero multiplier contributes zero. At multiplier j≠0 the two quadratic Gauss sums, after division by t, give a common unit-modulus factor times

    e_t(a/2) e_t(−j/4 − (a²+d b²)/(4j)).

If a²+d b²≠0, summing over j≠0 has absolute value ≤2√t by the Weil bound for Kloosterman sums. Otherwise it is a nontrivial linear character sum over K× and has absolute value 1. Excluding τ=0,1 removes at most two terms. A reference for the Kloosterman estimate is Gergely Harcos, *Weil’s bound for Kloosterman sums*. https://www.renyi.hu/~gharcos/weil.pdf

For fixed h,d,a,b, random antipodal choices give weight expectation 1/4 except at τ=1/2, where it is 1/2. Opposite nonzero parameters cannot occur because h≠0. The expected sum thus has absolute value at most √t/2+1. Changing one coin affects at most four τ values and two y values per τ. For the complex sum S, bounded differences on its real and imaginary parts give

    P(|S−E S|>v₀) ≤ 4 exp(−v₀²/(64m)).

Taking v₀=24√(t log(2t)) and union bounding over at most 2t³ tuples h,d,a,b gives probability tending to one that every sum with a≠0 is bounded by 25√(t log(2t))+2. The expected sum of |C(h)| in finite-field-flat.md is O(t^(3/2)); Markov's inequality gives that bound, with a larger absolute constant, with probability at least 3/4. These two desired events therefore hold for some common R.

## Fourier inversion and the excluded rows

Summing the estimates over h and including the possible tangent yields O(t^(3/2)√log(2t)) for every nonzero Fourier coefficient in ℓ(x). Removing repeated labels at the origin changes a coefficient by at most 2(m−1), as g≠0. The sparse correction from finite-field-flat.md adds at most ten ordered representations at each such g. These bounds apply to the restricted counts and Fourier coefficients because the summands have absolute value at most one. The normalized discrete Fourier coefficients of a cyclic interval have total absolute mass O(log(2t)), by the geometric series formula and the harmonic sum. Fourier inversion now proves the claimed estimate; its zero mode is exactly the indicated multiple of r_A(g).

The exclusion ℓ(u)=0 is essential when [F:K]>1 and ℓ is nonzero. Take nonzero u∈ker ℓ and z=c u² with c∈K. For any labeled pair, the equation for x/u has coefficients in K; odd extension degree implies all its roots are in K. All original first coordinates then lie on Ku and satisfy ℓ(x)=0. The bounded sparse correction preserves this concentration up to ten pairs. The estimate treats one specified digit and does not control a simultaneous system of carry directions.
